"""DASHI TG159. Moving cuts, continuous amplitudes and the TG158 pinching cost.

Uses Johl Brown / DASHI TG156 PO2 and TG158 JP1–4, dashi_agda 7a902b23.
New finite diagnostics and symbolic identities. No Wilson integral or gap claim.
Run with Python and SymPy, without floating-point comparisons.
"""
from itertools import product

import sympy as sp

checks = 0


def check(value):
    global checks
    if not value:
        raise AssertionError(value)
    checks += 1


def symbolic_controls():
    a, b, x, r = sp.symbols("a b x r", positive=True)
    # a,b are angular distances to the common boundary. The extra term
    # is nonnegative for a,b in [0, pi/2]. One cell gives equality.
    check(sp.trigsimp(sp.cos(a)*sp.cos(b) - sp.cos(a+b)
                      - sp.sin(a)*sp.sin(b)) == 0)
    check(sp.trigsimp(sp.cos(a)*sp.cos(b) + sp.sin(a)*sp.sin(b)
                      - sp.cos(a-b)) == 0)
    # The squared speed is constant. x = tau times the energy distance
    # and r = pi / (2 tau Delta).
    pair = sp.Matrix([sp.cos(r*x), sp.sin(r*x)])
    check(sp.trigsimp(pair.diff(x).dot(pair.diff(x)) - r**2) == 0)
    # The two slack functions vanish to first order at zero.
    # Their second derivatives below are nonnegative on the real axis.
    for slack, d2 in [(2*(sp.cosh(x)-1)-x**2, 4*sp.sinh(x/2)**2),
                      (x**2-2*(1-sp.cos(x)), 4*sp.sin(x/2)**2)]:
        check(slack.subs(x, 0) == slack.diff(x).subs(x, 0) == 0)
        check(sp.expand((slack.diff(x, 2)-d2).rewrite(sp.exp)) == 0)
    # C3 cycle with energies (0,0,d), amplitudes (1,1,t) before
    # normalization. Two equal crossing edges give this same ratio.
    t = sp.exp(-x)
    cost = (1-t)**2 + 2*t*(1-sp.cos(r*x))
    check(sp.limit(cost/(1-t)**2, x, 0) == 1+r**2)
    # Put a hard Q between the energies. The normalized pinching
    # residual tends to 2/9 even though the uncut deficit tends to 0.
    check(sp.limit(2*t**2/(3*(2+t**2)), x, 0) == sp.Rational(2, 9))
    check(sp.limit((1-t)**2/(2+t**2), x, 0) == 0)
    # Full hard bins with a random offset. For x<w=tau*Delta the cost
    # is linear, unlike the smooth cost. The ratio to sqrt(h) is nonzero.
    w = sp.symbols("w", positive=True)
    hard = ((1-t)**2 + 2*t*x/w)/(2+t**2)
    check(sp.limit(hard*sp.sqrt(2+t**2)/(1-t), x, 0) == 2/(sp.sqrt(3)*w))
    # y=1-sech(x). The hard-bin loss y+(1-y)x/w has decreasing slope in y
    # before x=w and is constant afterwards. The slope at w is positive.
    y = 1-1/sp.cosh(x)
    slope = sp.diff(y+(1-y)*x/w, x)/sp.diff(y, x)
    check(sp.simplify(slope - 1 - (sp.coth(x)-x)/w) == 0)
    check(sp.simplify(slope.diff(x) + (1+1/sp.sinh(x)**2)/w) == 0)
    # Smooth profile below the cap. tan(r*x) >= r*x >= r*tanh(x)
    # gives the sign of the bracket for 0 < r*x < pi/2.
    smooth = 1-sp.cos(r*x)/sp.cosh(x)
    slope = sp.cos(r*x)+r*sp.coth(x)*sp.sin(r*x)
    check(sp.simplify(smooth.diff(x)/y.diff(x) - slope) == 0)
    bracket = r*sp.cos(r*x)-sp.coth(x)*sp.sin(r*x)
    check(sp.simplify(slope.diff(x) - r*sp.coth(x)*bracket) == 0)
    check(sp.limit(slope, x, 0) == 1+r**2)


def windows(e, cutoff, width, centers):
    return sp.Matrix([sp.cos(sp.pi*sp.Rational(e-cutoff-k*width, 2*width))
                      if abs(e-cutoff-k*width) < width else 0 for k in centers])


def window_controls():
    # All integer-energy points. The two half-open cells meeting the
    # cut cover both clipped and retained endpoints, including boundaries.
    cutoff, width = 6, 3
    energies = range(16)
    full = {e: windows(e, cutoff, width, range(-2, 5)) for e in energies}
    kept = {e: full[e][2:, :] for e in energies}
    for e in energies:
        check(full[e].dot(full[e]) == 1)
        mass = kept[e].dot(kept[e])
        if e >= cutoff:
            check(mass == 1)
        elif e <= cutoff-width:
            check(mass == 0)
        else:
            check(0 < mass < 1)
    for e, f in product(energies, repeat=2):
        u, v = full[e], full[f]
        p, q = kept[e], kept[f]
        if min(e, f) >= cutoff and abs(e-f) <= width:
            check(p.dot(q) >= sp.cos(sp.pi*sp.Rational(abs(e-f), 2*width)))
        # tau = log 2. Bound the speed/tau ratio from below by
        # (31/10)/(2*width*(7/10)) using pi>31/10 and log 2 < 7/10.
        s, t = sp.Rational(1, 2**e), sp.Rational(1, 2**f)
        ratio_floor = sp.Rational(31, 14*width)
        cost = (s*u-t*v).dot(s*u-t*v)
        check((s*p-t*q).dot(s*p-t*q) <= cost)
        check(cost <= (1+ratio_floor**2)*(s-t)**2)


def matrix_controls():
    # Rotate a three-cycle so the actor mixes more than one other
    # eigenstate. Do not assume the cutoff commutes with this actor.
    cycle = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    vector = sp.Matrix([1, 2, -1])
    frame = sp.eye(3) - 2*vector*vector.T/vector.dot(vector)
    actor = frame*cycle*frame.T
    check(actor**3 == sp.eye(3) == actor*actor.T)
    width = 3
    for energies in [(0, 1, 2), (1, 2, 2), (0, 3, 7), (4, 4, 4), (2, 3, 4)]:
        s = [sp.Rational(1, 2**e) for e in energies]
        z = sum(t*t for t in s)
        thermal = sp.diag(*s)
        h = 1 - (thermal*actor*thermal*actor.T).trace()/z
        hard = smooth = 0
        for offset in range(width):
            # Integer energies make this exact integration over offsets.
            keys = [(e-offset)//width for e in energies]
            for key in set(keys):
                packet = sp.diag(*(t if k == key else 0 for t, k in zip(s, keys)))
                hard += (packet**2-packet*actor*packet*actor.T).trace()/(width*z)
        crossing = sum(s[i]*s[j]*actor[i, j]**2
                       * min(1, sp.Rational(abs(energies[i]-energies[j]), width))
                       for i, j in product(range(3), repeat=2))/z
        check(hard == h+crossing)
        for k in range(4):
            packet = sp.diag(*(t*windows(e, 2, width, [k])[0]
                               for t, e in zip(s, energies)))
            pinched = sum((actor**j*packet*(actor.T)**j for j in range(3)),
                          sp.zeros(3))/3
            residual = (packet-pinched)**2
            comm = actor*packet-packet*actor
            check(sp.expand(3*residual.trace() - (comm.T*comm).trace()) == 0)
            smooth += residual.trace()/z
        check(sp.simplify(3*smooth/2) <= (1+sp.Rational(31, 14*width)**2)*h)


if __name__ == "__main__":
    symbolic_controls()
    window_controls()
    matrix_controls()
    print(f"{checks} exact symbolic and finite packet checks PASS")
