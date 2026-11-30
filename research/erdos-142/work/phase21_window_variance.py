"""Test window-variance directions on all maximum caps, counting affine copies."""
from collections import Counter
from random import Random
from phase21_raw_shift_pilot import maximum_caps


def normalized_copies(A, p):
    return {tuple(sorted(((x-a)*pow(b-a, -1, p))%p for x in A))
            for a in A for b in A if a!=b}


def experiment(p):
    length = p//3
    caps = maximum_caps(p)
    seen = set()
    histogram = Counter()
    passes = certified = unrestricted = 0
    for points in caps:
        if points in seen:
            continue
        orbit = normalized_copies(points,p)
        seen.update(orbit)
        A = set(points)
        k = len(A)
        C = [sum((x+d)%p in A for x in A) for d in range(p)]
        # This equals the sum, over starts, of squared window occupancy.
        scores = {d: length*k + 2*sum((length-j)*C[(j*d)%p] for j in range(1,length))
                  for d in range(1,(p+1)//2)}
        peak = max(scores.values())
        best = {}
        for d in scores:
            windows = [sum((a+i*d)%p in A for i in range(length)) for a in range(p)]
            assert sum(v*v for v in windows) == scores[d]
            best[d] = max(windows)
        achieved = max(best[d] for d in scores if scores[d]==peak)
        required = (3*k*length+2*p-1)//(2*p)
        guaranteed = (peak+length*k-1)//(length*k)
        count = len(orbit)
        histogram[achieved,guaranteed] += count
        passes += count*(achieved>=required)
        certified += count*(guaranteed>=required)
        unrestricted += count*(max(best.values())>=required)
    assert seen==set(caps)
    print(p,"k",len(caps[0]),"width",length,"total",len(caps),
          "success: chosen / moment bound / all",passes,certified,unrestricted,
          "occupancy (chosen, moment bound)",sorted(histogram.items()),flush=True)
    return len(caps), passes, certified, unrestricted


def random_controls():
    rng = Random(142)
    for p,k in ((53,11),(59,12),(61,13),(67,13),(71,14),(73,14)):
        length = p//3
        passes = 0
        for _ in range(200):
            A = set(rng.sample(range(p),k))
            C = [sum((x+d)%p in A for x in A) for d in range(p)]
            scores = {d:sum((length-j)*C[j*d%p] for j in range(1,length))
                      for d in range(1,(p+1)//2)}
            peak = max(scores.values())
            occupancy = max(sum((a+i*d)%p in A for i in range(length))
                            for d in scores if scores[d]==peak for a in range(p))
            passes += 2*p*occupancy >= 3*k*length
        assert passes == 200
        print("random controls",p,passes,"of 200")


if __name__=="__main__":
    for p in (53,59,61,67,71,73):
        total,passed,certified,unrestricted = experiment(p)
        assert total == passed == unrestricted
    random_controls()

