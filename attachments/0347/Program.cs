using System.Collections.Concurrent;
using System.Diagnostics;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text.Json;

namespace Stage2;

public static class Program
{
    public const ulong VALID = 0x007F_7F7F_7F7F_7F7FUL;
    public static readonly ulong[] WRAP_Y = new ulong[7];
    public static readonly ulong[] NOWRAP_Y = new ulong[7];
    public static readonly (int dx, int dy)[] D24 = new (int dx, int dy)[24];

    public static readonly int[] IdToBit = new int[49];
    public static readonly int[] BitToId = new int[64];
    public static readonly ulong[] BitMaskById = new ulong[49];
    public static readonly (int x, int y)[] BitToCoord = new (int x, int y)[64];

    public static readonly ulong[,] NegTable = new ulong[7, 128];
    public static readonly ulong[,] HalfTable = new ulong[7, 128];

    public static readonly byte[] MapTargetBit = new byte[98784 * 49];
    public static readonly int[] MapInverseIdx = new int[98784];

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
                BitToCoord[bit] = (x, y);
            }
        }

        int dCount = 0;
        for (int dx = 0; dx < 7; dx++)
        {
            for (int dy = 0; dy < 7; dy++)
            {
                if (dx == 0 && dy == 0) continue;
                int ndx = (7 - dx) % 7, ndy = (7 - dy) % 7;
                if (dx < ndx || (dx == ndx && dy < ndy))
                    D24[dCount++] = (dx, dy);
            }
        }

        for (int x = 0; x < 7; x++)
        {
            int nx = (7 - x) % 7, hx = (4 * x) % 7;
            for (int rowMask = 0; rowMask < 128; rowMask++)
            {
                ulong neg = 0, half = 0;
                for (int y = 0; y < 7; y++)
                {
                    if ((rowMask & (1 << y)) != 0)
                    {
                        neg |= 1UL << (8 * nx + ((7 - y) % 7));
                        half |= 1UL << (8 * hx + ((4 * y) % 7));
                    }
                }
                NegTable[x, rowMask] = neg;
                HalfTable[x, rowMask] = half;
            }
        }

        int[] inv7 = { 0, 1, 4, 5, 2, 3, 6 };
        var frameToIdx = new int[49, 49, 49];
        int mapIdx = 0;
        for (int p0 = 0; p0 < 49; p0++)
        {
            int x0 = p0 / 7, y0 = p0 % 7;
            for (int p1 = 0; p1 < 49; p1++)
            {
                if (p1 == p0) continue;
                int ux = (p1 / 7 - x0 + 7) % 7, uy = (p1 % 7 - y0 + 7) % 7;
                for (int p2 = 0; p2 < 49; p2++)
                {
                    int vx = (p2 / 7 - x0 + 7) % 7, vy = (p2 % 7 - y0 + 7) % 7;
                    int det = (ux * vy - uy * vx) % 7;
                    if (det < 0) det += 7;
                    if (det == 0) continue;
                    int invDet = inv7[det];
                    int m00 = (vy * invDet) % 7, m01 = ((7 - vx) * invDet) % 7;
                    int m10 = ((7 - uy) * invDet) % 7, m11 = (ux * invDet) % 7;
                    frameToIdx[p0, p1, p2] = mapIdx;
                    int baseOff = mapIdx * 49;
                    for (int q = 0; q < 49; q++)
                    {
                        int qx = (q / 7 - x0 + 7) % 7, qy = (q % 7 - y0 + 7) % 7;
                        int tx = (m00 * qx + m01 * qy) % 7, ty = (m10 * qx + m11 * qy) % 7;
                        MapTargetBit[baseOff + q] = (byte)(8 * tx + ty);
                    }
                    mapIdx++;
                }
            }
        }

        for (int m = 0; m < 98784; m++)
        {
            int baseOff = m * 49;
            int q0 = BitToId[MapTargetBit[baseOff + 0]];
            int q1 = BitToId[MapTargetBit[baseOff + 7]];
            int q2 = BitToId[MapTargetBit[baseOff + 1]];
            MapInverseIdx[m] = frameToIdx[q0, q1, q2];
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong Shift(ulong s, int dx, int dy)
    {
        ulong sx = dx == 0 ? s : (((s << (8 * dx)) | (s >> (56 - 8 * dx))) & VALID);
        return dy == 0 ? sx : (((sx << dy) & NOWRAP_Y[dy]) | ((sx >> (7 - dy)) & WRAP_Y[dy]));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong Negate(ulong s)
    {
        return NegTable[0, (int)(s & 0x7F)]
             | NegTable[1, (int)((s >> 8) & 0x7F)]
             | NegTable[2, (int)((s >> 16) & 0x7F)]
             | NegTable[3, (int)((s >> 24) & 0x7F)]
             | NegTable[4, (int)((s >> 32) & 0x7F)]
             | NegTable[5, (int)((s >> 40) & 0x7F)]
             | NegTable[6, (int)((s >> 48) & 0x7F)];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong Half(ulong s)
    {
        return HalfTable[0, (int)(s & 0x7F)]
             | HalfTable[1, (int)((s >> 8) & 0x7F)]
             | HalfTable[2, (int)((s >> 16) & 0x7F)]
             | HalfTable[3, (int)((s >> 24) & 0x7F)]
             | HalfTable[4, (int)((s >> 32) & 0x7F)]
             | HalfTable[5, (int)((s >> 40) & 0x7F)]
             | HalfTable[6, (int)((s >> 48) & 0x7F)];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong Sumset(ulong a, ulong b)
    {
        ulong res = 0;
        while (a != 0)
        {
            int bit = BitOperations.TrailingZeroCount(a);
            a &= a - 1;
            var (x, y) = BitToCoord[bit];
            res |= Shift(b, x, y);
        }
        return res;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ulong MiddleCoreStep1Layer(ulong s)
    {
        ulong mid = 0;
        for (int i = 0; i < 24; i++)
        {
            var (dx, dy) = D24[i];
            mid |= Shift(s, dx, dy) & Shift(s, (7 - dx) % 7, (7 - dy) % 7);
        }
        return s & mid;
    }

    public static bool IsPeelable3Layer(ulong a0, ulong a1, ulong a2)
    {
        while ((a0 | a1 | a2) != 0)
        {
            ulong m0 = a1 & a2, m1 = a0 & a2, m2 = a0 & a1;
            for (int i = 0; i < 24; i++)
            {
                var (dx, dy) = D24[i];
                int ndx = (7 - dx) % 7, ndy = (7 - dy) % 7;
                ulong a0p = Shift(a0, dx, dy), a0m = Shift(a0, ndx, ndy);
                ulong a1p = Shift(a1, dx, dy), a1m = Shift(a1, ndx, ndy);
                ulong a2p = Shift(a2, dx, dy), a2m = Shift(a2, ndx, ndy);

                m0 |= (a0p & a0m) | (a1p & a2m) | (a1m & a2p);
                m1 |= (a1p & a1m) | (a0p & a2m) | (a0m & a2p);
                m2 |= (a2p & a2m) | (a0p & a1m) | (a0m & a1p);
            }
            ulong n0 = a0 & m0, n1 = a1 & m1, n2 = a2 & m2;
            if (n0 == a0 && n1 == a1 && n2 == a2) return false;
            a0 = n0; a1 = n1; a2 = n2;
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool IsSingletonZPeelableFast(
        ulong l0, ulong c0Init, ulong h0Init, ulong neg0Init,
        ulong l1, ulong c1Init, ulong h1Init,
        int zBit)
    {
        var (zx, zy) = BitToCoord[zBit];
        int dx2 = (2 * zx) % 7, dy2 = (2 * zy) % 7;
        int hzx = (4 * zx) % 7, hzy = (4 * zy) % 7;

        // Round 1 uses precomputed c0Init, h0Init, neg0Init, c1Init, h1Init!
        if ((Shift(neg0Init, dx2, dy2) & l1) == 0)
            return true;
        ulong a0 = c0Init | (l0 & Shift(h1Init, hzx, hzy));
        ulong a1 = c1Init | (l1 & Shift(h0Init, hzx, hzy));
        if (a0 == l0 && a1 == l1) return false;

        while (true)
        {
            if ((Shift(Negate(a0), dx2, dy2) & a1) == 0)
                return true;
            ulong n0 = MiddleCoreStep1Layer(a0) | (a0 & Shift(Half(a1), hzx, hzy));
            ulong n1 = MiddleCoreStep1Layer(a1) | (a1 & Shift(Half(a0), hzx, hzy));
            if (n0 == a0 && n1 == a1) return false;
            a0 = n0; a1 = n1;
        }
    }

    public readonly struct Layer19
    {
        public readonly ulong Mask;
        public readonly ulong Exposed;
        public Layer19(ulong m, ulong e) { Mask = m; Exposed = e; }
    }

    public struct ThreadStats
    {
        public long TotalPairs;
        public long Depth1Pass;
        public long Depth2Pass;
        public long SingletonPass;
        public long PairwiseCorePass;
        public long SolutionsFound;
    }

    public record NearMissRecord(int orb_i, int orb_j, ulong l0, ulong l1, ulong valid_singletons, int[][] pts0, int[][] pts1, int[][] cand_pts2);

    public static ConcurrentBag<NearMissRecord> NearMisses = new();

    static int[][] MaskToPts(ulong m)
    {
        var list = new List<int[]>();
        for (int id = 0; id < 49; id++)
            if ((m & BitMaskById[id]) != 0)
                list.Add(new[] { id / 7, id % 7 });
        return list.ToArray();
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool EvaluatePair(
        int orbI, int orbJ,
        ulong l0, ulong e0Init, ulong c0Init, ulong halfL0, ulong negL0,
        ulong l1, ulong e1Init,
        int targetK2,
        ref ThreadStats st,
        out ulong witnessL2)
    {
        witnessL2 = 0;
        st.TotalPairs++;

        ulong initAllowed = VALID & ~(l0 & l1);
        ulong halfL1 = Half(l1);
        ulong m0 = Sumset(halfL0, halfL1);
        ulong negL1 = Negate(l1);

        bool anyD1 = false;
        bool anySing = false;
        bool anyCore = false;

        Span<ulong> d2Envelopes = stackalloc ulong[64];
        int d2Count = 0;

        ulong e0 = e0Init;
        while (e0 != 0)
        {
            int u0Bit = BitOperations.TrailingZeroCount(e0);
            e0 &= e0 - 1;
            var (ux, uy) = BitToCoord[u0Bit];
            ulong allowed1 = initAllowed & ~(m0 & Shift(negL1, (2 * ux) % 7, (2 * uy) % 7));
            if (BitOperations.PopCount(allowed1) >= targetK2)
            {
                anyD1 = true;
                ulong a0Next = l0 ^ (1UL << u0Bit);
                ExpandDepth2(a0Next, l1, e1Init, negL1, halfL1, allowed1, targetK2, ref d2Envelopes, ref d2Count);
            }
        }

        ulong e1 = e1Init;
        while (e1 != 0)
        {
            int u1Bit = BitOperations.TrailingZeroCount(e1);
            e1 &= e1 - 1;
            var (ux, uy) = BitToCoord[u1Bit];
            ulong allowed1 = initAllowed & ~(m0 & Shift(negL0, (2 * ux) % 7, (2 * uy) % 7));
            if (BitOperations.PopCount(allowed1) >= targetK2)
            {
                anyD1 = true;
                ulong a1Next = l1 ^ (1UL << u1Bit);
                ulong e1Next = a1Next ^ MiddleCoreStep1Layer(a1Next);
                ExpandDepth2(l0, a1Next, e1Next, Negate(a1Next), Half(a1Next), allowed1, targetK2, ref d2Envelopes, ref d2Count);
            }
        }

        if (anyD1) st.Depth1Pass++;
        if (d2Count > 0)
        {
            st.Depth2Pass++;

            ulong unionEnv = 0;
            for (int k = 0; k < d2Count; k++) unionEnv |= d2Envelopes[k];

            int rem = BitOperations.PopCount(unionEnv);
            if (rem < targetK2) return false;

            ulong c1Init = l1 ^ e1Init;
            ulong validSing = 0;
            int survCnt = 0;
            ulong u = unionEnv;
            while (u != 0)
            {
                if (survCnt + rem < targetK2) return false;
                int bit = BitOperations.TrailingZeroCount(u);
                u &= u - 1;
                rem--;
                if (IsSingletonZPeelableFast(l0, c0Init, halfL0, negL0, l1, c1Init, halfL1, bit))
                {
                    validSing |= 1UL << bit;
                    survCnt++;
                }
            }

            for (int k = 0; k < d2Count; k++)
            {
                ulong surv = d2Envelopes[k] & validSing;
                if (BitOperations.PopCount(surv) >= targetK2)
                {
                    anySing = true;
                    if (CheckCoreAndClique(l0, l1, surv, targetK2, out bool passedCore, out ulong w))
                    {
                        if (passedCore) anyCore = true;
                        st.SingletonPass++;
                        st.PairwiseCorePass++;
                        st.SolutionsFound++;
                        witnessL2 = w;
                        return true;
                    }
                    if (passedCore) anyCore = true;
                }
            }
            if (anySing)
            {
                st.SingletonPass++;
                NearMisses.Add(new NearMissRecord(orbI, orbJ, l0, l1, validSing, MaskToPts(l0), MaskToPts(l1), MaskToPts(validSing)));
            }
            if (anyCore) st.PairwiseCorePass++;
        }
        return false;
    }

    static void ExpandDepth2(
        ulong a0, ulong a1, ulong e1, ulong negA1, ulong halfA1,
        ulong allowed1, int targetK2,
        ref Span<ulong> d2Envelopes, ref int d2Count)
    {
        ulong m1 = Sumset(Half(a0), halfA1);
        ulong e0 = a0 ^ MiddleCoreStep1Layer(a0);
        ulong negA0 = Negate(a0);

        while (e0 != 0)
        {
            int u0Bit = BitOperations.TrailingZeroCount(e0);
            e0 &= e0 - 1;
            var (ux, uy) = BitToCoord[u0Bit];
            ulong allowed2 = allowed1 & ~(m1 & Shift(negA1, (2 * ux) % 7, (2 * uy) % 7));
            if (BitOperations.PopCount(allowed2) >= targetK2)
                AddUniqueEnvelope(allowed2, ref d2Envelopes, ref d2Count);
        }

        while (e1 != 0)
        {
            int u1Bit = BitOperations.TrailingZeroCount(e1);
            e1 &= e1 - 1;
            var (ux, uy) = BitToCoord[u1Bit];
            ulong allowed2 = allowed1 & ~(m1 & Shift(negA0, (2 * ux) % 7, (2 * uy) % 7));
            if (BitOperations.PopCount(allowed2) >= targetK2)
                AddUniqueEnvelope(allowed2, ref d2Envelopes, ref d2Count);
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static void AddUniqueEnvelope(ulong env, ref Span<ulong> list, ref int count)
    {
        for (int i = 0; i < count; i++)
        {
            if ((env & list[i]) == env) return;
            if ((list[i] & env) == list[i]) { list[i] = env; return; }
        }
        if (count < list.Length)
            list[count++] = env;
    }

    public static bool CheckCoreAndClique(ulong l0, ulong l1, ulong candMask, int targetK2, out bool passedCore, out ulong witnessL2)
    {
        passedCore = false;
        witnessL2 = 0;
        Span<int> bits = stackalloc int[49];
        int n = 0;
        ulong tmp = candMask;
        while (tmp != 0)
        {
            int b = BitOperations.TrailingZeroCount(tmp);
            tmp &= tmp - 1;
            bits[n++] = b;
        }
        if (n < targetK2) return false;

        Span<ulong> adj = stackalloc ulong[n];
        for (int i = 0; i < n; i++)
        {
            for (int j = i + 1; j < n; j++)
            {
                ulong pair = (1UL << bits[i]) | (1UL << bits[j]);
                if (IsPeelable3Layer(l0, l1, pair))
                {
                    adj[i] |= 1UL << j;
                    adj[j] |= 1UL << i;
                }
            }
        }

        ulong active = (1UL << n) - 1UL;
        bool changed = true;
        while (changed)
        {
            changed = false;
            ulong cur = active;
            while (cur != 0)
            {
                int i = BitOperations.TrailingZeroCount(cur);
                cur &= cur - 1;
                if (BitOperations.PopCount(adj[i] & active) < targetK2 - 1)
                {
                    active ^= 1UL << i;
                    changed = true;
                    if (BitOperations.PopCount(active) < targetK2) return false;
                }
            }
        }

        passedCore = true;
        ulong[] adjArr = adj.ToArray();
        int[] bitsArr = bits.Slice(0, n).ToArray();
        ulong found = 0;

        bool Dfs(ulong chosenL2, int chosenCnt, ulong availIdx)
        {
            int need = targetK2 - chosenCnt;
            if (need == 0)
            {
                if (IsPeelable3Layer(l0, l1, chosenL2))
                {
                    found = chosenL2;
                    return true;
                }
                return false;
            }
            if (BitOperations.PopCount(availIdx) < need) return false;
            if (chosenCnt >= 4 && (chosenCnt % 3 == 0) && !IsPeelable3Layer(l0, l1, chosenL2))
                return false;

            while (availIdx != 0)
            {
                if (BitOperations.PopCount(availIdx) < need) return false;
                int v = BitOperations.TrailingZeroCount(availIdx);
                availIdx ^= 1UL << v;
                if (Dfs(chosenL2 | (1UL << bitsArr[v]), chosenCnt + 1, availIdx & adjArr[v]))
                    return true;
            }
            return false;
        }

        if (Dfs(0UL, 0, active))
        {
            witnessL2 = found;
            return true;
        }
        return false;
    }

    public static ulong ApplyMap(ulong s, int mapIdx)
    {
        int baseOff = mapIdx * 49;
        ulong res = 0;
        while (s != 0)
        {
            int bit = BitOperations.TrailingZeroCount(s);
            s &= s - 1;
            res |= 1UL << MapTargetBit[baseOff + BitToId[bit]];
        }
        return res;
    }

    public record OrbitRecord(ulong mask, int stab, int orbit_size, int[][] points);

    public static void Main(string[] args)
    {
        var swTotal = Stopwatch.StartNew();
        Init();
        string orb19Path = args.Length > 0 ? args[0] : "orbits_19.json";
        var orb19 = JsonSerializer.Deserialize<List<OrbitRecord>>(File.ReadAllText(orb19Path))!;

        var orbitArrays = new Layer19[orb19.Count][];
        int stab2OrbitIdx = -1;

        for (int i = 0; i < orb19.Count; i++)
            if (orb19[i].stab == 2) stab2OrbitIdx = i;

        Parallel.For(0, orb19.Count, i =>
        {
            ulong rep = orb19[i].mask;
            var set = new HashSet<ulong>(98784);
            for (int m = 0; m < 98784; m++) set.Add(ApplyMap(rep, m));
            var masks = set.ToArray();
            Array.Sort(masks);
            var arr = new Layer19[masks.Length];
            for (int k = 0; k < masks.Length; k++)
            {
                ulong m = masks[k];
                arr[k] = new Layer19(m, m ^ MiddleCoreStep1Layer(m));
            }
            orbitArrays[i] = arr;
        });
        Console.WriteLine($"Expanded all 89 orbits (8,742,384 Layer19 sets) in {swTotal.ElapsedMilliseconds} ms.");

        // Burnside exact orbit counts for pairs of 19-point peelable layers
        {
            var orbStarSet = orbitArrays[stab2OrbitIdx].Select(x => x.Mask).ToHashSet();
            int idMap = -1;
            for (int m = 0; m < 98784; m++)
            {
                bool isId = true;
                for (int q = 0; q < 49; q++)
                    if (MapTargetBit[m * 49 + q] != IdToBit[q]) { isId = false; break; }
                if (isId) { idMap = m; break; }
            }

            long[] fixInStar = new long[98784];
            Parallel.For(0, 98784, m =>
            {
                if (m == idMap) { fixInStar[m] = orbStarSet.Count; return; }
                if (MapInverseIdx[m] != m) { fixInStar[m] = 0; return; }
                long c = 0;
                foreach (ulong s in orbStarSet)
                    if (ApplyMap(s, m) == s) c++;
                fixInStar[m] = c;
            });

            BigInteger sumFixId = 0, sumFixSwap = 0;
            for (int m = 0; m < 98784; m++)
            {
                long f = fixInStar[m] + (m == idMap ? (8742384 - orbStarSet.Count) : 0);
                sumFixId += (BigInteger)f * f;

                bool m2IsId = (MapInverseIdx[m] == m);
                long fSq;
                if (m2IsId) fSq = 8742384;
                else
                {
                    int bOff = m * 49;
                    int p0 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + 0]]]];
                    int p1 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + 7]]]];
                    int p2 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + 1]]]];
                    int q0 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + p0]]]];
                    int q1 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + p1]]]];
                    int q2 = BitToId[MapTargetBit[bOff + BitToId[MapTargetBit[bOff + p2]]]];
                    if (q0 == 0 && q1 == 7 && q2 == 1)
                    {
                        long c = 0;
                        foreach (ulong s in orbStarSet)
                            if (ApplyMap(ApplyMap(s, m), m) == s) c++;
                        fSq = c;
                    }
                    else fSq = 0;
                }
                sumFixSwap += fSq;
            }
            Console.WriteLine($"Burnside exact: AGL_2-orbits of ordered (L0,L1) = {sumFixId / 98784} (rem {sumFixId % 98784})");
            Console.WriteLine($"Burnside exact: (AGL_2 x S_2)-orbits of unordered {{L0,L1}} = {(sumFixId + sumFixSwap) / 197568} (rem {(sumFixId + sumFixSwap) % 197568})");
        }

        var pairTasks = new List<(int i, int j)>(4005);
        for (int i = 0; i < orb19.Count; i++)
            for (int j = i; j < orb19.Count; j++)
                pairTasks.Add((i, j));

        var globalStats = new ThreadStats();
        object lockObj = new object();
        int completedTasks = 0;
        var swSearch = Stopwatch.StartNew();

        Parallel.ForEach(
            Partitioner.Create(0, pairTasks.Count, 1),
            () => new ThreadStats(),
            (range, state, localSt) =>
            {
                for (int tIdx = range.Item1; tIdx < range.Item2; tIdx++)
                {
                    var (i, j) = pairTasks[tIdx];
                    ulong l0 = orb19[i].mask;
                    ulong c0 = MiddleCoreStep1Layer(l0);
                    ulong e0 = l0 ^ c0;
                    ulong h0 = Half(l0);
                    ulong n0 = Negate(l0);

                    var arrJ = orbitArrays[j];
                    for (int idx = 0; idx < arrJ.Length; idx++)
                    {
                        var item = arrJ[idx];
                        if (EvaluatePair(i, j, l0, e0, c0, h0, n0, item.Mask, item.Exposed, 18, ref localSt, out ulong w))
                        {
                            Console.WriteLine($"COUNTEREXAMPLE FOUND! i={i}, j={j}, L0={l0}, L1={item.Mask}, L2={w}");
                        }
                    }

                    int done = Interlocked.Increment(ref completedTasks);
                    if (done % 1000 == 0 || done == pairTasks.Count)
                    {
                        Console.WriteLine($"Progress: {done}/{pairTasks.Count} orbit-pairs ({swSearch.Elapsed.TotalSeconds:F1} s)");
                    }
                }
                return localSt;
            },
            localSt =>
            {
                lock (lockObj)
                {
                    globalStats.TotalPairs += localSt.TotalPairs;
                    globalStats.Depth1Pass += localSt.Depth1Pass;
                    globalStats.Depth2Pass += localSt.Depth2Pass;
                    globalStats.SingletonPass += localSt.SingletonPass;
                    globalStats.PairwiseCorePass += localSt.PairwiseCorePass;
                    globalStats.SolutionsFound += localSt.SolutionsFound;
                }
            });

        var sortedMisses = NearMisses.OrderBy(x => x.orb_i).ThenBy(x => x.orb_j).ThenBy(x => x.l1).ToList();
        File.WriteAllText("near_misses_52.json", JsonSerializer.Serialize(sortedMisses, new JsonSerializerOptions { WriteIndented = true }));

        Console.WriteLine("=== STAGE 2 EXHAUSTIVE (19, 19, 18) RESULTS ===");
        Console.WriteLine($"Elapsed search time : {swSearch.Elapsed.TotalSeconds:F2} s");
        Console.WriteLine($"Total (R_i, L_1) pairs (0<=i<=j<89): {globalStats.TotalPairs:N0}");
        Console.WriteLine($"Depth-1 envelope >= 18             : {globalStats.Depth1Pass:N0}");
        Console.WriteLine($"Depth-2 envelope >= 18             : {globalStats.Depth2Pass:N0}");
        Console.WriteLine($"Singleton peelable >= 18           : {globalStats.SingletonPass:N0} (saved {sortedMisses.Count} to near_misses_52.json)");
        Console.WriteLine($"Pairwise 17-core >= 18             : {globalStats.PairwiseCorePass:N0}");
        Console.WriteLine($"Peelable 56-point (19,19,18) sets  : {globalStats.SolutionsFound:N0}");
    }
}
