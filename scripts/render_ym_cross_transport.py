#!/usr/bin/env python3
"""Render the self-contained TG142 visual proof to stdout or a named HTML file.

DASHI extension of TG140 OD1–2 and TG141 OG1–3 by Johl Brown / DASHI
(ChatGPT-assisted), chboishabba/dashi_agda@5a58e8d0. Ring coordinates
are computed from the actual arc lengths. The four-state demonstration uses
scripts/check_ym_joint_wilson.py, slow_limit (Wilson, Confinement of quarks,
DOI 10.1103/PhysRevD.10.2445). No lattice data are sampled.
"""
import argparse
from math import cos, pi, sin
from pathlib import Path


def ring():
    """L = 6, b = 2. The first and second tests both run top to bottom."""
    def point(t, radius=116):
        theta = (t - 1) * pi / 6
        return f'{200 + radius*sin(theta):.3f} {162 - radius*cos(theta):.3f}'

    def arc(start, end, direction, color, marker=''):
        # Split the arrow at an interior point to keep labels off the arrowhead.
        return (f'<path d="M{point(start)} A116 116 0 0 {direction} {point(end)}" '
                f'stroke="{color}" stroke-width="6" fill="none" {marker}/>')

    paths = []
    for start, end, color, key in [(2, 6, '#006760', 'first'),
                                   (0, -4, '#904510', 'second')]:
        mid = (start + end) / 2
        paths.append(arc(start, mid, int(start < end), color,
                         f'marker-end="url(#{key})"'))
        paths.append(arc(mid, end, int(start < end), color))
    for start in (0, 6):
        paths.append(arc(start, start + 2, 1, '#6c7783'))
        x, y = point(start + 1).split()
        paths.append(f'<path d="M{x} {y} m0 -11 v22" stroke="#182c43" stroke-width="3"/>')
    for t, label in [(0, '0'), (2, 'b'), (6, 'L'), (8, 'L + b')]:
        x, y = point(t).split()
        tx, ty = point(t, 145).split()
        paths.append(f'<circle cx="{x}" cy="{y}" r="8" fill="white" stroke="#152c40" stroke-width="3"/>'
                     f'<text x="{tx}" y="{float(ty)+6}">{label}</text>')
    return '\n'.join(paths)


PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>What two arcs can measure · DASHI TG142</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f4ee;color:#152c40;font:17px/1.52 system-ui,sans-serif}
main{margin:auto;max-width:1110px;padding:36px 24px}header{max-width:840px}
h1,h2,p,figure{margin:0}h1{font:normal clamp(2.25rem,5vw,3.7rem)/1.08 Georgia,serif;letter-spacing:-.035em;margin:.25em 0}
h2{font-size:1.24rem;line-height:1.28;margin-bottom:.65em}p+p,p+details{margin-top:.72em}
.kicker,small,footer{font-size:.88rem;color:#475969}.kicker{font-weight:700;letter-spacing:.11em}
.grid{display:grid;gap:20px;grid-template-columns:1fr 1fr;margin:24px 0 20px}
section{padding:24px;background:white;border:1px solid #d4d9d5;border-radius:15px;min-width:0}
.step{color:#006760;margin-right:10px}svg{display:block;width:100%;max-width:390px;margin:0 auto}
svg text{font:bold 18px system-ui,sans-serif;text-anchor:middle;fill:#152c40}
.first{color:#006760;fill:#006760}.second{color:#904510;fill:#904510}
.eq{font:1.2rem/1.5 Georgia,serif;background:#eff6f4;border-left:4px solid #006760;margin:16px 0;padding:12px 15px;overflow-wrap:anywhere}
details{margin-top:14px}summary{cursor:pointer;font-weight:650;color:#164e70;padding:8px 0}
:focus-visible{outline:3px solid #1950ad;outline-offset:4px}
.controls{display:grid;grid-template-columns:2fr 3fr;gap:24px;margin:20px 0;align-items:center}
label,output,.row{font-weight:650}output,.row{font-variant-numeric:tabular-nums}
input{display:block;width:100%;accent-color:#006760;min-height:44px;margin:0}
.ends,.row{display:flex;justify-content:space-between;flex-wrap:wrap;gap:5px}
.track{margin:6px 0 12px;height:16px;background:#edf0ef;border-radius:3px;overflow:hidden}
.track div{height:100%;background:currentColor}
.note{padding:15px;background:#fff4e7;border-left:4px solid #904510}
footer{margin-top:22px}a{color:#164e70}sub,sup{line-height:0}
section+section.example{margin-top:20px}
select{display:block;width:100%;background:white;color:inherit;font:inherit;min-height:46px;padding:5px;border:1px solid #475969;border-radius:6px;margin:8px 0 16px}
.faces{display:flex;justify-content:space-around;gap:8px;flex-wrap:wrap;text-align:center}
.faces div{display:flex;justify-content:center}
.faces b{display:grid;place-items:center;background:#eff6f4;border:2px solid #006760;width:54px;height:54px;line-height:1.2}
.faces b+b{border-left:0}
.faces small{display:block;margin-top:5px}
@media(max-width:780px){.grid,.controls{grid-template-columns:1fr}main{padding:24px 12px}section{padding:18px}}
@media print{body{background:white;font-size:11pt}main{padding:0}section{break-inside:avoid}details>*{display:block}*{print-color-adjust:exact}}
</style></head><body><main>
<header><div class="kicker">DASHI &nbsp; / &nbsp; YANG–MILLS &nbsp; / &nbsp; TG142</div>
<h1>What two arcs can measure</h1>
<p>Imagine a film of a field that loops back to its first frame. Can we tell how much a signal changes midway through the film by looking at just four frames? The answer depends on which measurements we keep.</p></header>
<div class="grid"><section>
<h2><span class="step">01</span>Read the same loop twice</h2>
<p>Time runs clockwise. Pick a rule φ that assigns a number to an ordered pair of frames. Apply it to each long colored arc, following the arrows.</p>
<figure><svg viewBox="0 0 400 324" role="img" aria-labelledby="ringtitle ringdesc">
<title id="ringtitle">Two ordered pairs in one period of length 2L</title>
<desc id="ringdesc">The right arc goes clockwise from b to L. The left goes counterclockwise from zero to L plus b. The two grey gaps each last b steps and are cut in half at the ticks.</desc>
<defs>
<marker id="first" viewBox="0 0 10 10" refX="5" refY="5" orient="auto" markerWidth="3.7" markerHeight="3.7"><path d="M0 0L10 5L0 10Z" fill="#006760"/></marker>
<marker id="second" viewBox="0 0 10 10" refX="5" refY="5" orient="auto" markerWidth="3.7" markerHeight="3.7"><path d="M0 0L10 5L0 10Z" fill="#904510"/></marker>
</defs>
@RING@
<text x="200" y="24">gap b</text><text x="200" y="314">gap b</text>
<text x="200" y="131">period 2L</text>
<text x="200" y="162" class="first">Right · b → L</text>
<text x="200" y="193" class="second">Left · 0 → L + b</text>
</svg>
<figcaption>Each colored arc lasts <b>L − b</b> steps. The left reading runs backwards, so both readings start beside the same gap. Here L = 6 and b = 2.</figcaption></figure>
</section>
<section>
<h2><span class="step">02</span>Cut both gaps in half</h2>
<p>Hold the frames at the two ticks fixed. The two halves now vary independently under the transfer law. Reflection gives them the same average reading <b>g</b>. So their average product, given those frames, is <b>g²</b>.</p>
<div class="eq">Cross cost = average of right × left<br>= average of g² ≥ 0</div>
<p>Take three signal readings b steps apart. Add the outer two and subtract twice the middle one. Average this difference with the tick frames fixed. Call the result <b>Y</b> and its mean square <b>E</b>. The response <b>m</b> is the negative average of Y times g.</p>
<div class="eq">m² / cross cost ≤ E &nbsp; (positive cost)</div>
<p>This is the squared length of the part of Y we can see along one direction. With several rules, use their span. Repeated rules add no new direction. When the span contains Y, the bound is exact.</p>
<details><summary>Show the transfer calculation</summary>
<p>Take a symmetric positive transfer K with strictly positive kernel, even b and 2L-period normalization Z = Tr K<sup>2L</sup>. For a real test set z(x,y) = K<sup>L−b</sup>(x,y) φ(x,y) / √Z and Tz = K<sup>b/2</sup> z K<sup>b/2</sup>.</p>
<p>Dividing Tz pointwise by K<sup>L</sup>/√Z gives g. The tick pair has density (K<sup>L</sup>(x,y))²/Z, so the cross cost is ‖Tz‖². In these kernel coordinates we use Y for the same conditional change weighted by K<sup>L</sup>/√Z.</p>
<p>TG141 gives m = −⟨Y,Tz⟩. Cauchy–Schwarz gives the bound and zero response at zero cost. For a dictionary, with P equal to four times the Gram matrix of the Tz vectors, the projected energy is 4mᵀP†m. The dagger inverts only positive eigenvalues.</p>
</details></section></div>
<section>
<h2><span class="step">03</span>Which square changed?</h2>
<p>In a four-state model, each square carries a sign, its magnetic flux. Call the signs P and Q. The loop around both squares has sign h = PQ because their shared edge occurs twice. Compare two frames, x and y.</p>
<div class="controls"><div>
<label for="pair">Choose a change</label>
<select id="pair">
<option value="0">Flip P with Q positive</option>
<option value="1">Flip P with Q negative</option>
<option value="2">Flip both together</option>
<option value="3">Keep both fixed</option>
</select>
<div class="faces">
<figure>Frame x<div><b id="px">P +1</b><b id="qx">Q +1</b></div><small id="hx">h = +1</small></figure>
<figure>Frame y<div><b id="py">P −1</b><b id="qy">Q +1</b></div><small id="hy">h = −1</small></figure>
</div></div>
<div aria-live="polite" aria-atomic="true">
<p>Multiply each sign by its later value. A negative result means the sign flipped.</p>
<div class="eq">P, Q, h products &nbsp; <strong id="products">−1, +1, −1</strong></div>
<p>Now compare the changes themselves. Δ means the later value minus the earlier one.</p>
<div class="eq">−Δ(P + Q) × Δh = <strong id="mixed">−4</strong></div>
<p id="why">The sum and the enclosing sign both fall.</p>
</div></div>
<p><b>Try the first two choices.</b> The three products match, yet the mixed reading switches from −4 to +4. The surrounding square determines the sign of the response. Adding separate readings of each frame spends the leading part of the cost on identical pairs. The mixed reading vanishes on those pairs and recovers the leading change for h.</p>
<details><summary>Where this example applies</summary>
<p>This finite ℤ₂ Wilson strip uses different couplings in time and space. Keep the number of steps fixed, let t = exp(−β<sub>time</sub>) approach zero and set exp(β<sub>space</sub>) = 1 + t/2. For the enclosing loop, the first nonzero coefficient of the unnormalized midpoint change is twice the mixed reading times the number of single edges producing the flip. Each one-square flip has three such edges. So the first two choices contribute −24 and +24, cancelling in any test that sees only the three products. This calculation does not fix the physical time as the lattice changes.</p>
</details></section>
<section class="example">
<h2><span class="step">04</span>Slow the signal down</h2>
<p>In this two-state example the steady mode stays fixed. The other keeps a fraction <b>v</b> of its size every b steps. Compare the midpoint energy E with the first change’s mean square D. Move v toward one to see what a perfectly matched rule can still miss about the physics.</p>
<div class="controls"><div>
<label for="speed">Fraction retained &nbsp; v = <output id="val" for="speed">0.400</output></label>
<input id="speed" type="range" min="200" max="999" value="400" step="1" aria-valuetext="0.400">
<div class="ends"><small>0.200 · faster decay</small><small>0.999 · slower</small></div>
</div><div aria-live="polite" aria-atomic="true">
<div class="row first"><span>Exact cross estimate · E/D</span><span id="exact">0.900000</span></div>
<div class="track" aria-hidden="true"><div id="xbar" class="first" style="width:28.125%"></div></div>
<div class="row second"><span>Linear sum estimate · 4m²/(CD)</span><span id="linear">0.734694</span></div>
<div class="track" aria-hidden="true"><div id="lbar" class="second" style="width:22.9591836735%"></div></div>
<small>Both bars use a fixed scale from 0 to 3.2.</small>
</div></div>
<noscript><p>Static example at v = 0.400. At v = 0.999 both estimates round to 0.000001.</p></noscript>
<p class="note"><b>The limit matters.</b> Even perfect recovery gives E/D = (1 − v)²/v, which tends to zero. The example tests the algebra. Proving a mass gap still requires showing that the actual interacting Wilson theory excludes such slow behavior on the required physical scales.</p>
<details><summary>Check the two-state formulas</summary>
<p>Choose K<sup>b</sup> with eigenvalues 1 and v and symmetric and antisymmetric eigenvectors. The slice rule +1 or −1 swaps these modes. Use equal padding and the matching additive endpoint test. Only the two off-diagonal entries contribute, so Tz is proportional to Y for 0 &lt; v &lt; 1.</p>
<p>On either entry, the cross cost has weight v. The squared sum of the two extensions, C, has weight (1 + v)². Their ratio gives the linear estimate 4(1 − v)²/(1 + v)². TG116’s nonlinear Jensen bound also reaches the exact value in this single-ratio example. At v = 1 the first change vanishes, so the ratio is undefined there.</p>
</details></section>
<footer>Johl Brown / DASHI · ChatGPT-assisted · Finite transfer calculation.
<a href="https://github.com/chboishabba/dashi_agda/blob/5a58e8d0ef1e82f5a63498519320e293b8c7f738/Docs/physics/YMClayP408OverlapPhysicalDual20261214.md">TG140 · bridge law</a> and
<a href="https://github.com/chboishabba/dashi_agda/blob/5a58e8d0ef1e82f5a63498519320e293b8c7f738/Docs/physics/YMClayP408OverlapLoopGram20261214.md">TG141 · response</a>.</footer>
</main><script>
const byId = id => document.getElementById(id);
const pair = byId('pair');
const choices = [
  [1,1,-1,1,'The sum and the enclosing sign both fall.'],
  [1,-1,-1,-1,'The sum falls while the enclosing sign rises.'],
  [1,1,-1,-1,'Both squares flip, so the enclosing sign stays fixed.'],
  [1,1,1,1,'The frames agree. Both changes vanish.']
];
function signed(n){ return n < 0 ? '−'+(-n) : n > 0 ? '+'+n : '0'; }
function updatePair(){
  const [p,q,r,s,why] = choices[pair.selectedIndex];
  for(const [id,n] of [['px',p],['qx',q],['py',r],['qy',s],['hx',p*q],['hy',r*s]]){
    byId(id).textContent = (id[0]==='h' ? 'h = ' : id[0].toUpperCase()+' ')+signed(n);
  }
  byId('products').textContent = [p*r,q*s,p*q*r*s].map(signed).join(', ');
  byId('mixed').textContent = signed(-(r+s-p-q)*(r*s-p*q));
  byId('why').textContent = why;
}
pair.addEventListener('change', updatePair);
updatePair();
const speed = byId('speed');
function update(){
  const v = Number(speed.value)/1000, exact = (1-v)**2/v, linear = 4*((1-v)/(1+v))**2;
  byId('val').value = v.toFixed(3);
  speed.setAttribute('aria-valuetext', v.toFixed(3));
  for (const [key,bar,value] of [['exact','xbar',exact], ['linear','lbar',linear]]) {
    byId(key).textContent = value.toFixed(6);
    byId(bar).style.width = (100*value/3.2)+'%';
  }
}
speed.addEventListener('input',update);
update();
</script></body></html>"""


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', nargs='?', type=Path)
    args = parser.parse_args()
    html = PAGE.replace('@RING@', ring())
    if args.output:
        args.output.write_text(html + '\n', encoding='utf-8')
    else:
        print(html)
