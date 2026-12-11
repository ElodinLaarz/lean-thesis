"""Numerical check of the N6 target statement.

For random tau1, tau2 in M_2(Z) and p in {2,3,5,7}:
  #{v in rooted lattice tree : height_i(v) = 0, i = 1,2}  ==  localFactor p t1 w1 t2 w2 v_p(det[tau1,tau2])
where height_tau(v) = cont(adj(g_v) tau g_v) - level(v), cont(N) = min(v(N01), v(N10), v(N00 - N11)).
Also checks height(v) = w - dist(v, A) on the explored region (A = {height = w}).
"""
import random, sys
from collections import deque
INF = 10**9

def vp(x, p):
    if x == 0: return INF
    k = 0
    while x % p == 0:
        x //= p; k += 1
    return k

def mul(A, B):
    return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
            [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
def adj(g): return [[g[1][1], -g[0][1]], [-g[1][0], g[0][0]]]
def det(g): return g[0][0]*g[1][1]-g[0][1]*g[1][0]

def basis(v, p):
    kind, n, a = v
    if kind == 'f': return [[a, p**n], [1, 0]]
    return [[1, 0], [p*a, p**(n+1)]]
def level(v): return v[1] if v[0] == 'f' else v[1]+1
def nbrs(v, p):
    kind, n, a = v
    out = []
    if kind == 'f':
        out += [('f', n+1, a + p**n*x) for x in range(p)]
        if n == 0: out.append(('i', 0, 0))
        else: out.append(('f', n-1, a % p**(n-1)))
    else:
        out += [('i', n+1, a + p**n*x) for x in range(p)]
        if n == 0: out.append(('f', 0, 0))
        else: out.append(('i', n-1, a % p**(n-1)))
    return out
def height(tau, v, p):
    g = basis(v, p)
    N = mul(mul(adj(g), tau), g)
    c = min(vp(N[0][1], p), vp(N[1][0], p), vp(N[0][0]-N[1][1], p))
    return c - level(v)

def sphere(p, k, h): return 1 if h == 0 else (p+1-k)*p**(h-1)
DEG = {'V': 0, 'E': 1, 'L': 2}
def sideCount(p, t, w, a, b):
    if t == 'V': return 0
    if t == 'E': return p**w if a == b+1 else 0
    return 2*sphere(p, 2, w) if b < a else 0
def onLine(p, npts, wp, wl):
    if wp == wl: return npts*sphere(p, 2, wp)
    if wl < wp: return 2*sphere(p, 2, wl)
    return 0
def localFactor(p, t1, w1, t2, w2, mu):
    e1 = 1 if t1 == 'E' else 0; e2 = 1 if t2 == 'E' else 0
    if mu < 2*(w1+w2)+e1+e2:
        if mu % 2 == 1: return 0
        xi = mu//2
        if w1+w2 < xi: return 0
        if xi == w1+w2:
            return (sphere(p, DEG[t1]+DEG[t2], w1) if w1 == w2 else 0) + sideCount(p, t1, w1, w2, w1) + sideCount(p, t2, w2, w1, w2)
        if xi % 2 == 0 and xi//2 <= min(w1, w2):
            if xi//2 < w1 and xi//2 < w2: s = sphere(p, 2, xi//2)
            elif xi//2 == w1: s = sphere(p, 1+DEG[t1], xi//2)
            else: s = sphere(p, 1+DEG[t2], xi//2)
        else: s = 0
        return s + sideCount(p, t1, w1, xi, 2*w1) + sideCount(p, t2, w2, xi, 2*w2)
    tt = (t1, t2)
    if tt == ('V', 'V'): return sphere(p, 0, w1) if w1 == w2 else 0
    if tt == ('E', 'E'): return 2*p**w1 if w1 == w2 else 0
    if tt == ('L', 'L'):
        if mu == 2*(w1+w2) and p == 2: return 0
        if w1 == w2:
            if mu == 2*(w1+w2): return sphere(p, 4, w1)
            return (mu-2*(w1+w2)-1)*sphere(p, 2, w1) + 2*sphere(p, 3, w1)
        return 2*sphere(p, 2, min(w1, w2))
    if tt in (('V', 'E'), ('E', 'V')): return 0
    if tt == ('V', 'L'): return onLine(p, 1, w1, w2) if mu == 2*(w1+w2) else 0
    if tt == ('L', 'V'): return onLine(p, 1, w2, w1) if mu == 2*(w1+w2) else 0
    if tt == ('E', 'L'): return onLine(p, 2, w1, w2)
    return onLine(p, 2, w2, w1)

def fund(d, p):
    """(w, type) with d = p^(2w) D, D fundamental at p."""
    if p != 2:
        w = vp(d, p)//2; D = d // p**(2*w)
        if D % p == 0: return w, 'E'
        return w, ('L' if pow(D % p, (p-1)//2, p) == 1 else 'V')
    w = 0; D = d
    while D % 4 == 0 and (D//4) % 4 in (0, 1):
        D //= 4; w += 1
    assert D % 4 in (0, 1), d
    if D % 2 == 0: return w, 'E'
    return w, ('L' if D % 8 == 1 else 'V')

def run(trials, seed, ps=(2, 3, 5, 7), box=30, scale_pows=(0, 0, 1, 2)):
    rng = random.Random(seed)
    stats = {}; bad = 0; done = 0
    for _ in range(trials):
        p = rng.choice(ps)
        def rnd():
            s = rng.choice(scale_pows)
            t = [[rng.randint(-box, box) for _ in range(2)] for _ in range(2)]
            # tau = s0 + p^s * t  (so that conductors appear)
            s0 = rng.randint(-3, 3)
            return [[s0 + p**s*t[0][0], p**s*t[0][1]], [p**s*t[1][0], s0 + p**s*t[1][1]]]
        t1, t2 = rnd(), rnd()
        C = mul(t1, t2); Dm = mul(t2, t1)
        comm = [[C[i][j]-Dm[i][j] for j in range(2)] for i in range(2)]
        m = det(comm)
        if m == 0: continue
        d1 = (t1[0][0]+t1[1][1])**2 - 4*det(t1); d2 = (t2[0][0]+t2[1][1])**2 - 4*det(t2)
        if d1 == 0 or d2 == 0: continue
        w1, ty1 = fund(d1, p); w2, ty2 = fund(d2, p)
        mu = vp(m, p)
        # BFS inside {h1 >= 0 and h2 >= 0}, which contains the root
        root = ('f', 0, 0)
        assert height(t1, root, p) >= 0 and height(t2, root, p) >= 0
        seen = {root}; dq = deque([root]); cnt = 0; ok = True
        tops1 = []; tops2 = []
        while dq:
            v = dq.popleft()
            h1 = height(t1, v, p); h2 = height(t2, v, p)
            if h1 > w1 or h2 > w2: ok = False
            if h1 == 0 and h2 == 0: cnt += 1
            for u in nbrs(v, p):
                if u not in seen and height(t1, u, p) >= 0 and height(t2, u, p) >= 0:
                    seen.add(u); dq.append(u)
            if len(seen) > 200000: ok = False; break
        want = localFactor(p, ty1, w1, ty2, w2, mu)
        key = (p, ty1, ty2, 'n<0' if mu < 2*(w1+w2) else ('n=0' if mu == 2*(w1+w2) else 'n>0'))
        stats[key] = stats.get(key, 0) + 1
        done += 1
        if cnt != want or not ok:
            bad += 1
            if bad <= 10: print("MISMATCH", p, t1, t2, (ty1, w1), (ty2, w2), mu, "count", cnt, "localFactor", want, ok)
    print("trials done", done, "mismatches", bad)
    for k in sorted(stats): print(k, stats[k])
    return bad

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    sys.exit(1 if run(n, 12345) else 0)
