using System.Collections.Concurrent;
using System.Diagnostics;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text.Json;

namespace Stage1;

public static class Program
{
    public const ulong VALID = 0x007F_7F7F_7F7F_7F7FUL;
    public static readonly ulong[] WRAP_Y = new ulong[7];
    public static readonly ulong[] NOWRAP_Y = new ulong[7];

    // 24 antipodal half-space directions in (Z/7)^2 \ {(0,0)}
    public static readonly (int dx, int dy)[] D24 = new (int dx, int dy)[24];

    // Bit positions of the 49 points id = 7*x + y -> bit = 8*x + y
    public static readonly int[] IdToBit = new int[49];
    public static readonly int[] BitToId = new int[64];
    public static readonly ulong[] BitMaskById = new ulong[49];

    // 56 affine lines of (Z/7)^2 as 56 bitboards
    public static readonly ulong[] Lines56 = new ulong[56];
    // For each point id (0..48), the 8 line bitboards passing through it
    public static readonly ulong[][] PointLines = new ulong[49][];

    // All 98,784 elements of AGL_2(Z/7): each maps point id (0..48) -> image bitMask
    // For fast application, wait: we mostly use frame-based canonicalization!
    // Let's also precompute the unique affine map sending (p0, p1, p2) -> ((0,0), (1,0), (0,1))
    // for every non-collinear triple (p0, p1, p2) in {0..48}^3!
    // Wait: 49*49*49 = 117,649 triples! Precomputing a lookup from triple -> map index (0..98783)
    // and storing for each of the 98,784 maps an array of 7 byte-lookup tables (7 * 128 * 8 bytes = 7 KB per map -> 700 MB? Too big!)
    // Or storing 49 byte/ushort target-bit indices (49 bytes per map * 98,784 = 4.8 MB total!! Fits in L3 cache!!).
    public static readonly byte[] MapTargetBit = new byte[98784 * 49];
    public static readonly int[,,] FrameToMapIdx = new int[49, 49, 49];

    // Line parameterization: for ordered pair (p0, p1) with p0 != p1, the 5 other points t=2..6 of p0 + t*(p1 - p0)
    public static readonly int[,,] LineParamId = new int[49, 49, 7];
    public static readonly ulong[,] PairLineMask = new ulong[49, 49];

    static void Init()
    {
        for (int dy = 1; dy < 7; dy++)
        {
            ulong rowMask = (1UL << dy) - 1UL;
            ulong w = 0;
            for (int x = 0; x < 7; x++) w |= rowMask << (8 * x);
            WRAP_Y[dy] = w;
            NOWRAP_Y[dy] = VALID ^ w;
        }

        Array.Fill(BitToId, -1);
        for (int x = 0; x < 7; x++)
        {
            for (int y = 0; y < 7; y++)
            {
                int id = 7 * x + y;
                int bit = 8 * x + y;
                IdToBit[id] = bit;
                BitToId[bit] = id;
                BitMaskById[id] = 1UL << bit;
            }
        }

        int dCount = 0;
        for (int dx = 0; dx < 7; dx++)
        {
            for (int dy = 0; dy < 7; dy++)
            {
                if (dx == 0 && dy == 0) continue;
                int ndx = (7 - dx) % 7;
                int ndy = (7 - dy) % 7;
                if (dx < ndx || (dx == ndx && dy < ndy))
                {
                    D24[dCount++] = (dx, dy);
                }
            }
        }
        if (dCount != 24) throw new Exception("Expected 24 directions");

        // Verify Shift on all 49 points and all 49 shifts
        for (int x = 0; x < 7; x++)
        {
            for (int y = 0; y < 7; y++)
            {
                ulong single = 1UL << (8 * x + y);
                for (int dx = 0; dx < 7; dx++)
                {
                    for (int dy = 0; dy < 7; dy++)
                    {
                        ulong shifted = Shift(single, dx, dy);
                        int ex = (x + dx) % 7;
                        int ey = (y + dy) % 7;
                        ulong expected = 1UL << (8 * ex + ey);
                        if (shifted != expected)
                            throw new Exception($"Shift mismatch at ({x},{y}) by ({dx},{dy})");
                    }
                }
            }
        }

        // Build 56 affine lines
        // 8 slopes: (1, 0..6) and (0, 1)
        var slopes = new List<(int sx, int sy)>();
        for (int m = 0; m < 7; m++) slopes.Add((1, m));
        slopes.Add((0, 1));
        int lineIdx = 0;
        var ptLineLists = new List<ulong>[49];
        for (int i = 0; i < 49; i++) ptLineLists[i] = new List<ulong>(8);

        foreach (var (sx, sy) in slopes)
        {
            var seen = new HashSet<ulong>();
            for (int x0 = 0; x0 < 7; x0++)
            {
                for (int y0 = 0; y0 < 7; y0++)
                {
                    ulong mask = 0;
                    for (int t = 0; t < 7; t++)
                    {
                        int px = (x0 + t * sx) % 7;
                        int py = (y0 + t * sy) % 7;
                        mask |= 1UL << (8 * px + py);
                    }
                    if (seen.Add(mask))
                    {
                        Lines56[lineIdx++] = mask;
                        for (int id = 0; id < 49; id++)
                        {
                            if ((mask & BitMaskById[id]) != 0)
                                ptLineLists[id].Add(mask);
                        }
                    }
                }
            }
        }
        if (lineIdx != 56) throw new Exception($"Expected 56 lines, got {lineIdx}");
        for (int i = 0; i < 49; i++)
        {
            if (ptLineLists[i].Count != 8) throw new Exception("Expected 8 lines per point");
            PointLines[i] = ptLineLists[i].ToArray();
        }

        // Line parameterization for ordered distinct pairs (p0, p1)
        for (int p0 = 0; p0 < 49; p0++)
        {
            int x0 = p0 / 7, y0 = p0 % 7;
            for (int p1 = 0; p1 < 49; p1++)
            {
                if (p0 == p1) continue;
                int x1 = p1 / 7, y1 = p1 % 7;
                int dx = (x1 - x0 + 7) % 7;
                int dy = (y1 - y0 + 7) % 7;
                ulong lmask = 0;
                for (int t = 0; t < 7; t++)
                {
                    int px = (x0 + t * dx) % 7;
                    int py = (y0 + t * dy) % 7;
                    int pid = 7 * px + py;
                    LineParamId[p0, p1, t] = pid;
                    lmask |= BitMaskById[pid];
                }
                PairLineMask[p0, p1] = lmask;
            }
        }

        // Precompute all 98,784 affine maps from frames (p0, p1, p2) -> ((0,0), (1,0), (0,1))
        int[] inv7 = { 0, 1, 4, 5, 2, 3, 6 };
        for (int i = 0; i < 49; i++)
            for (int j = 0; j < 49; j++)
                for (int k = 0; k < 49; k++)
                    FrameToMapIdx[i, j, k] = -1;

        int mapIdx = 0;
        for (int p0 = 0; p0 < 49; p0++)
        {
            int x0 = p0 / 7, y0 = p0 % 7;
            for (int p1 = 0; p1 < 49; p1++)
            {
                if (p1 == p0) continue;
                int ux = (p1 / 7 - x0 + 7) % 7;
                int uy = (p1 % 7 - y0 + 7) % 7;
                for (int p2 = 0; p2 < 49; p2++)
                {
                    int vx = (p2 / 7 - x0 + 7) % 7;
                    int vy = (p2 % 7 - y0 + 7) % 7;
                    int det = (ux * vy - uy * vx) % 7;
                    if (det < 0) det += 7;
                    if (det == 0) continue; // collinear

                    int invDet = inv7[det];
                    // Matrix M = [u v] maps (1,0)->u, (0,1)->v.
                    // We want M^{-1} * (p - p0):
                    // M^{-1} = invDet * [ vy  -vx ]
                    //                   [ -uy  ux ]
                    int m00 = (vy * invDet) % 7;
                    int m01 = ((7 - vx) * invDet) % 7;
                    int m10 = ((7 - uy) * invDet) % 7;
                    int m11 = (ux * invDet) % 7;

                    FrameToMapIdx[p0, p1, p2] = mapIdx;
                    int baseOff = mapIdx * 49;
                    for (int q = 0; q < 49; q++)
                    {
                        int qx = (q / 7 - x0 + 7) % 7;
                        int qy = (q % 7 - y0 + 7) % 7;
                        int tx = (m00 * qx + m01 * qy) % 7;
                        int ty = (m10 * qx + m11 * qy) % 7;
                        MapTargetBit[baseOff + q] = (byte)(8 * tx + ty);
                    }
                    mapIdx++;
                }
            }
        }
        if (mapIdx != 98784) throw new Exception($"Expected 98784 affine maps, got {mapIdx}");
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong Shift(ulong s, int dx, int dy)
    {
        ulong sx = dx == 0 ? s : (((s << (8 * dx)) | (s >> (56 - 8 * dx))) & VALID);
        return dy == 0 ? sx : (((sx << dy) & NOWRAP_Y[dy]) | ((sx >> (7 - dy)) & WRAP_Y[dy]));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong MiddleCoreStep(ulong s)
    {
        ulong mid = 0;
        for (int i = 0; i < 24; i++)
        {
            var (dx, dy) = D24[i];
            int ndx = (7 - dx) % 7;
            int ndy = (7 - dy) % 7;
            mid |= Shift(s, dx, dy) & Shift(s, ndx, ndy);
        }
        return s & mid;
    }

    public static bool IsPeelable(ulong s)
    {
        while (s != 0)
        {
            ulong next = MiddleCoreStep(s);
            if (next == s) return false;
            s = next;
        }
        return true;
    }

    // Naive direct definition check for cross-validation inside C#
    public static bool IsPeelableNaive(ulong s)
    {
        var pts = new List<(int x, int y)>();
        for (int id = 0; id < 49; id++)
            if ((s & BitMaskById[id]) != 0)
                pts.Add((id / 7, id % 7));

        bool changed = true;
        while (pts.Count > 0 && changed)
        {
            changed = false;
            for (int i = 0; i < pts.Count; i++)
            {
                var py = pts[i];
                bool isMid = false;
                for (int a = 0; a < pts.Count && !isMid; a++)
                {
                    for (int b = a + 1; b < pts.Count; b++)
                    {
                        var px = pts[a];
                        var pz = pts[b];
                        if ((px.x + pz.x) % 7 == (2 * py.x) % 7 &&
                            (px.y + pz.y) % 7 == (2 * py.y) % 7)
                        {
                            isMid = true;
                            break;
                        }
                    }
                }
                if (!isMid)
                {
                    pts.RemoveAt(i);
                    changed = true;
                    break;
                }
            }
        }
        return pts.Count == 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong ApplyMap(ulong s, int mapIdx)
    {
        int baseOff = mapIdx * 49;
        ulong res = 0;
        while (s != 0)
        {
            int bit = BitOperations.TrailingZeroCount(s);
            s &= s - 1;
            int id = BitToId[bit];
            res |= 1UL << MapTargetBit[baseOff + id];
        }
        return res;
    }

    // Exact canonical form + stabilizer size under AGL_2(Z/7)
    public static (ulong canon, int stab) Canonicalize(ulong s)
    {
        int k = BitOperations.PopCount(s);
        if (k == 0) return (0UL, 98784);
        if (k == 1) return (1UL, 2016); // (0,0)
        if (k == 2) return ((1UL << 0) | (1UL << 8), 84); // (0,0) and (1,0): 49*48/2 = 1176, 98784/1176 = 84

        // Extract point ids
        Span<int> pts = stackalloc int[k];
        ulong tmp = s;
        int idx = 0;
        while (tmp != 0)
        {
            int bit = BitOperations.TrailingZeroCount(tmp);
            tmp &= tmp - 1;
            pts[idx++] = BitToId[bit];
        }

        // Check if collinear (only possible for peelable sets if k <= 4)
        ulong line01 = PairLineMask[pts[0], pts[1]];
        if ((s & ~line01) == 0)
        {
            // Collinear: brute force all 98,784 maps (only happens for a tiny handful of sets at k=3,4!)
            ulong bestCol = ulong.MaxValue;
            int stabCol = 0;
            for (int m = 0; m < 98784; m++)
            {
                ulong img = ApplyMap(s, m);
                if (img < bestCol) { bestCol = img; stabCol = 1; }
                else if (img == bestCol) stabCol++;
            }
            return (bestCol, stabCol);
        }

        // Compute AGL_2-invariant point signature for each point in pts:
        // Multiset of counts |line \cap S| over the 8 lines through p (each in 1..7),
        // plus peeling round of p!
        Span<int> peelRound = stackalloc int[49];
        ulong cur = s;
        int r = 1;
        while (cur != 0)
        {
            ulong next = MiddleCoreStep(cur);
            ulong peeled = cur ^ next;
            while (peeled != 0)
            {
                int b = BitOperations.TrailingZeroCount(peeled);
                peeled &= peeled - 1;
                peelRound[BitToId[b]] = r;
            }
            if (next == cur) break;
            cur = next;
            r++;
        }

        Span<ulong> ptSig = stackalloc ulong[k];
        Span<int> hist = stackalloc int[8];
        ulong minPtSig = ulong.MaxValue;
        for (int i = 0; i < k; i++)
        {
            int pid = pts[i];
            hist.Clear();
            var plines = PointLines[pid];
            for (int l = 0; l < 8; l++)
            {
                int cnt = BitOperations.PopCount(s & plines[l]);
                hist[cnt]++;
            }
            ulong sig = (ulong)peelRound[pid];
            for (int c = 7; c >= 1; c--)
                sig = (sig << 4) | (uint)hist[c];
            ptSig[i] = sig;
            if (sig < minPtSig) minPtSig = sig;
        }

        // Pair signature for (pts[i], pts[j]): parameterized 7-bit mask along line(p_i, p_j) + ptSig[j]
        // First find minimum (ptSig[i], pairSig(i, j)) across all i with ptSig[i]==minPtSig and j != i
        ulong minPairSig = ulong.MaxValue;
        for (int i = 0; i < k; i++)
        {
            if (ptSig[i] != minPtSig) continue;
            int p0 = pts[i];
            for (int j = 0; j < k; j++)
            {
                if (i == j) continue;
                int p1 = pts[j];
                uint lmask7 = 0;
                for (int t = 2; t < 7; t++)
                {
                    if ((s & BitMaskById[LineParamId[p0, p1, t]]) != 0)
                        lmask7 |= 1u << t;
                }
                ulong psig = (ptSig[j] << 8) | lmask7;
                if (psig < minPairSig) minPairSig = psig;
            }
        }

        // Now find minimum 3rd-point signature over valid non-collinear triples achieving (minPtSig, minPairSig)
        ulong minThirdSig = ulong.MaxValue;
        for (int i = 0; i < k; i++)
        {
            if (ptSig[i] != minPtSig) continue;
            int p0 = pts[i];
            for (int j = 0; j < k; j++)
            {
                if (i == j) continue;
                int p1 = pts[j];
                uint lmask7 = 0;
                for (int t = 2; t < 7; t++)
                    if ((s & BitMaskById[LineParamId[p0, p1, t]]) != 0)
                        lmask7 |= 1u << t;
                if (((ptSig[j] << 8) | lmask7) != minPairSig) continue;

                ulong lineMask = PairLineMask[p0, p1];
                for (int m = 0; m < k; m++)
                {
                    int p2 = pts[m];
                    if ((lineMask & BitMaskById[p2]) != 0) continue; // collinear
                    uint l02 = 0, l12 = 0;
                    for (int t = 2; t < 7; t++)
                    {
                        if ((s & BitMaskById[LineParamId[p0, p2, t]]) != 0) l02 |= 1u << t;
                        if ((s & BitMaskById[LineParamId[p1, p2, t]]) != 0) l12 |= 1u << t;
                    }
                    ulong tsig = (ptSig[m] << 16) | (l02 << 8) | l12;
                    if (tsig < minThirdSig) minThirdSig = tsig;
                }
            }
        }

        ulong best = ulong.MaxValue;
        int stab = 0;
        for (int i = 0; i < k; i++)
        {
            if (ptSig[i] != minPtSig) continue;
            int p0 = pts[i];
            for (int j = 0; j < k; j++)
            {
                if (i == j) continue;
                int p1 = pts[j];
                uint lmask7 = 0;
                for (int t = 2; t < 7; t++)
                    if ((s & BitMaskById[LineParamId[p0, p1, t]]) != 0)
                        lmask7 |= 1u << t;
                if (((ptSig[j] << 8) | lmask7) != minPairSig) continue;

                ulong lineMask = PairLineMask[p0, p1];
                for (int m = 0; m < k; m++)
                {
                    int p2 = pts[m];
                    if ((lineMask & BitMaskById[p2]) != 0) continue;
                    uint l02 = 0, l12 = 0;
                    for (int t = 2; t < 7; t++)
                    {
                        if ((s & BitMaskById[LineParamId[p0, p2, t]]) != 0) l02 |= 1u << t;
                        if ((s & BitMaskById[LineParamId[p1, p2, t]]) != 0) l12 |= 1u << t;
                    }
                    ulong tsig = (ptSig[m] << 16) | (l02 << 8) | l12;
                    if (tsig != minThirdSig) continue;

                    int mapId = FrameToMapIdx[p0, p1, p2];
                    ulong img = ApplyMap(s, mapId);
                    if (img < best) { best = img; stab = 1; }
                    else if (img == best) stab++;
                }
            }
        }
        return (best, stab);
    }

    public static (ulong canon, int stab) CanonicalizeBruteForce(ulong s)
    {
        ulong best = ulong.MaxValue;
        int stab = 0;
        for (int m = 0; m < 98784; m++)
        {
            ulong img = ApplyMap(s, m);
            if (img < best) { best = img; stab = 1; }
            else if (img == best) stab++;
        }
        return (best, stab);
    }

    public static void Main(string[] args)
    {
        var swTotal = Stopwatch.StartNew();
        Init();
        Console.WriteLine($"Init complete in {swTotal.ElapsedMilliseconds} ms.");

        // Cross-check IsPeelable vs IsPeelableNaive and Canonicalize vs CanonicalizeBruteForce on 500 random sets
        var rng = new Random(142);
        for (int trial = 0; trial < 500; trial++)
        {
            int sz = rng.Next(0, 25);
            ulong mask = 0;
            while (BitOperations.PopCount(mask) < sz)
                mask |= BitMaskById[rng.Next(49)];
            bool p1 = IsPeelable(mask);
            bool p2 = IsPeelableNaive(mask);
            if (p1 != p2) throw new Exception($"Peelable mismatch on trial {trial}");
            if (p1 && trial < 100)
            {
                var cFast = Canonicalize(mask);
                var cBrute = CanonicalizeBruteForce(mask);
                if (cFast.stab != cBrute.stab)
                    throw new Exception($"Stab mismatch: fast={cFast}, brute={cBrute}");
                for (int r = 0; r < 10; r++)
                {
                    ulong transformed = ApplyMap(mask, rng.Next(98784));
                    var cTrans = Canonicalize(transformed);
                    if (cTrans != cFast)
                        throw new Exception($"Invariance mismatch: orig={cFast}, trans={cTrans}");
                }
                if (Canonicalize(cFast.canon) != cFast)
                    throw new Exception("Idempotence failed!");
            }
        }
        Console.WriteLine("Self-tests (500 random peelability + 100 brute-force canonicalizations) PASSED.");

        // Breadth-first orbit enumeration for k = 0..21
        var currentOrbits = new List<(ulong mask, int stab)> { (0UL, 98784) };
        Console.WriteLine($"k= 0: orbits=1, total_sets=1");

        var savedOrbits = new Dictionary<int, List<(ulong mask, int stab)>> { [0] = currentOrbits };

        for (int k = 1; k <= 21; k++)
        {
            var sw = Stopwatch.StartNew();
            var nextDict = new ConcurrentDictionary<ulong, int>();

            Parallel.ForEach(Partitioner.Create(0, currentOrbits.Count), range =>
            {
                var localSeen = new Dictionary<ulong, int>();
                for (int idx = range.Item1; idx < range.Item2; idx++)
                {
                    ulong baseMask = currentOrbits[idx].mask;
                    // Also precompute full lines (lines already having 4 points in baseMask cannot accept a 5th!)
                    ulong forbidden = baseMask;
                    for (int l = 0; l < 56; l++)
                    {
                        if (BitOperations.PopCount(baseMask & Lines56[l]) >= 4)
                            forbidden |= Lines56[l];
                    }

                    ulong candidates = VALID & ~forbidden;
                    while (candidates != 0)
                    {
                        int bit = BitOperations.TrailingZeroCount(candidates);
                        candidates &= candidates - 1;
                        ulong ext = baseMask | (1UL << bit);
                        if (IsPeelable(ext))
                        {
                            var (canon, stab) = Canonicalize(ext);
                            localSeen[canon] = stab;
                        }
                    }
                }
                foreach (var kv in localSeen)
                    nextDict.TryAdd(kv.Key, kv.Value);
            });

            var nextList = nextDict.Select(kv => (mask: kv.Key, stab: kv.Value))
                                   .OrderBy(x => x.mask)
                                   .ToList();

            BigInteger totalSets = 0;
            foreach (var item in nextList)
            {
                if (98784 % item.stab != 0)
                    throw new Exception($"Invalid stabilizer {item.stab} does not divide 98784!");
                totalSets += 98784 / item.stab;
            }

            Console.WriteLine($"k={k,2}: orbits={nextList.Count,8}, total_sets={totalSets,14}  ({sw.ElapsedMilliseconds} ms)");
            savedOrbits[k] = nextList;
            currentOrbits = nextList;
            if (currentOrbits.Count == 0) break;
        }

        // Brute-force verify ALL k=19 and k=18 stabilizer sizes (or sample if k=18 is large)
        if (savedOrbits.TryGetValue(19, out var orb19))
        {
            Console.WriteLine($"Verifying all {orb19.Count} k=19 orbits by full 98,784-map brute-force...");
            var bruteCanonSet = new HashSet<ulong>();
            foreach (var (mask, stab) in orb19)
            {
                if (!IsPeelableNaive(mask)) throw new Exception("k=19 orbit failed naive peelability!");
                var brute = CanonicalizeBruteForce(mask);
                if (brute.stab != stab)
                    throw new Exception($"k=19 orbit stab mismatch: {stab} vs {brute.stab}");
                if (!bruteCanonSet.Add(brute.canon))
                    throw new Exception("Duplicate k=19 orbit under brute-force AGL_2!");
            }
            Console.WriteLine($"All {orb19.Count} k=19 orbits verified distinct and exact under full AGL_2(Z/7)!");

            SaveOrbitsJson("orbits_19.json", orb19);
        }

        if (savedOrbits.TryGetValue(18, out var orb18))
        {
            Console.WriteLine($"Verifying all {orb18.Count} k=18 orbits with naive peelability + full brute-force AGL_2...");
            var bruteCanon18 = new ConcurrentDictionary<ulong, byte>();
            Parallel.For(0, orb18.Count, i =>
            {
                var (mask, stab) = orb18[i];
                if (!IsPeelableNaive(mask)) throw new Exception("k=18 orbit failed naive peelability!");
                var brute = CanonicalizeBruteForce(mask);
                if (brute.stab != stab)
                    throw new Exception($"k=18 orbit stab mismatch at {i}");
                if (!bruteCanon18.TryAdd(brute.canon, 1))
                    throw new Exception($"Duplicate k=18 orbit under brute-force AGL_2 at {i}!");
            });
            Console.WriteLine($"All {orb18.Count} k=18 orbits verified distinct and exact under full AGL_2(Z/7)!");
            SaveOrbitsJson("orbits_18.json", orb18);
        }

        Console.WriteLine($"Stage 1 finished in {swTotal.Elapsed.TotalSeconds:F2} s.");
    }

    static void SaveOrbitsJson(string filename, List<(ulong mask, int stab)> orbits)
    {
        var records = new List<object>(orbits.Count);
        foreach (var (mask, stab) in orbits)
        {
            var pts = new List<int[]>();
            for (int id = 0; id < 49; id++)
                if ((mask & BitMaskById[id]) != 0)
                    pts.Add(new[] { id / 7, id % 7 });
            records.Add(new { mask, stab, orbit_size = 98784 / stab, points = pts });
        }
        File.WriteAllText(filename, JsonSerializer.Serialize(records, new JsonSerializerOptions { WriteIndented = true }));
    }
}
