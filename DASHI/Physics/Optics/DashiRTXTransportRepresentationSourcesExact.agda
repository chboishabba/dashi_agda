module DASHI.Physics.Optics.DashiRTXTransportRepresentationSourcesExact where

-- Extend the existing Kajiya source owner, not a competing transport atlas.
import DASHI.Physics.Optics.DashiRTXAdaptiveTransportSourceAtlasExact as Existing
import DASHI.Physics.Foundations.PathIntegralExperimentalSourceRegistryExact as Sources

kajiyaRenderingEquation1986 : Sources.SourceReference
kajiyaRenderingEquation1986 = Existing.kajiyaRenderingEquation1986

beamTracing1984 : Sources.SourceReference
beamTracing1984 = Sources.sourceReference
  "Paul Heckbert; Pat Hanrahan"
  "Beam tracing polygonal objects"
  "SIGGRAPH 1984"
  1984
  "https://publications.ri.cmu.edu/beam-tracing-polygonal-objects"
  "polygonal beam trees and virtual-image reflection precedent; not DASHI chart admission"

porterDuff1984 : Sources.SourceReference
porterDuff1984 = Sources.sourceReference
  "Thomas Porter; Tom Duff"
  "Compositing digital images"
  "SIGGRAPH 1984"
  1984
  "10.1145/800031.808606"
  "ordered alpha compositing; not physical scattering or arbitrary order interchange"

hierarchicalRadiosity1991 : Sources.SourceReference
hierarchicalRadiosity1991 = Sources.sourceReference
  "Pat Hanrahan; David Salzman; Larry Aupperle"
  "A rapid hierarchical radiosity algorithm"
  "SIGGRAPH 1991"
  1991
  "https://graphics.stanford.edu/papers/rad/"
  "error-driven hierarchical form factors; not a universal sublinear transport theorem"

prt2002 : Sources.SourceReference
prt2002 = Sources.sourceReference
  "Peter-Pike Sloan; Jan Kautz; John Snyder"
  "Precomputed Radiance Transfer for Real-Time Rendering in Dynamic, Low-Frequency Lighting Environments"
  "SIGGRAPH 2002"
  2002
  "https://www.microsoft.com/en-us/research/publication/precomputed-radiance-transfer-real-time-rendering-dynamic-low-frequency-lighting-environments/"
  "linear light transfer for fixed transport and low-frequency illumination"

waveletPRT2003 : Sources.SourceReference
waveletPRT2003 = Sources.sourceReference
  "Ren Ng; Ravi Ramamoorthi; Pat Hanrahan"
  "All-frequency shadows using non-linear wavelet lighting approximation"
  "SIGGRAPH 2003"
  2003
  "10.1145/882262.882280"
  "wavelet lighting coefficient selection for fixed precomputed transfer"

waveletBRDF2004 : Sources.SourceReference
waveletBRDF2004 = Sources.sourceReference
  "Ren Ng; Ravi Ramamoorthi; Pat Hanrahan"
  "Triple Product Wavelet Integrals for All-Frequency Relighting"
  "SIGGRAPH 2004"
  2004
  "https://graphics.berkeley.edu/papers/Ng-TPW-2004-07/"
  "triple products of lighting, visibility and BRDF factors"

dynamicPRT2007 : Sources.SourceReference
dynamicPRT2007 = Sources.sourceReference
  "Kei Iwasaki; Yoshinori Dobashi; Fujiichi Yoshimoto; Tomoyuki Nishita"
  "Precomputed Radiance Transfer for Dynamic Scenes Taking into Account Light Interreflection"
  "Eurographics Symposium on Rendering"
  2007
  "https://diglib.eg.org/items/f008ee57-4485-440a-966d-d8c57caa5334"
  "rigid-object dynamic interreflection with diffuse and glossy materials"

ptt2007 : Sources.SourceReference
ptt2007 = Sources.sourceReference
  "Xin Sun et al."
  "Interactive relighting with dynamic BRDFs"
  "SIGGRAPH 2007"
  2007
  "10.1145/1276377.1276411"
  "precomputed transfer tensors for nonlinear material response; high-frequency specular handled separately"

glossyProbe2020 : Sources.SourceReference
glossyProbe2020 = Sources.sourceReference
  "Simon Rodriguez; Thomas Leimkühler; Siddhant Prakash; Chris Wyman; Peter Shirley; George Drettakis"
  "Glossy Probe Reprojection for Interactive Global Illumination"
  "SIGGRAPH Asia 2020"
  2020
  "10.1145/3414685.3417823"
  "multiple glossy interactions stored in probes and reprojected; approximate roughness filtering"

nerf2020 : Sources.SourceReference
nerf2020 = Sources.sourceReference
  "Ben Mildenhall; Pratul P. Srinivasan; Matthew Tancik; Jonathan T. Barron; Ravi Ramamoorthi; Ren Ng"
  "NeRF: Representing Scenes as Neural Radiance Fields for View Synthesis"
  "ECCV 2020"
  2020
  "10.1007/978-3-030-58452-8_24"
  "learned density and view-dependent radiance with volume integration; fixed appearance not general relighting"

nrc2021 : Sources.SourceReference
nrc2021 = Sources.sourceReference
  "Thomas Müller; Fabrice Rousselle; Jan Novák; Alexander Keller"
  "Real-time neural radiance caching for path tracing"
  "SIGGRAPH 2021"
  2021
  "10.1145/3450626.3459812"
  "online neural radiance cache; not an exact transport closure"

instantNGP2022 : Sources.SourceReference
instantNGP2022 = Sources.sourceReference
  "Thomas Müller; Alex Evans; Christoph Schied; Alexander Keller"
  "Instant neural graphics primitives with a multiresolution hash encoding"
  "SIGGRAPH 2022"
  2022
  "10.1145/3528223.3530127"
  "multiresolution hash encoding and efficient training; not a physical relighting theorem"

gs2023 : Sources.SourceReference
gs2023 = Sources.sourceReference
  "Bernhard Kerbl; Georgios Kopanas; Thomas Leimkühler; George Drettakis"
  "3D Gaussian Splatting for Real-Time Radiance Field Rendering"
  "SIGGRAPH 2023"
  2023
  "10.1145/3592433"
  "anisotropic Gaussian rasterization and ordered blending; not a general transport solver"

dynamicGS2026 : Sources.SourceReference
dynamicGS2026 = Sources.sourceReference
  "Chenxiao Hu; Meng Gai; Guoping Wang; Sheng Li"
  "Dynamic Global Illumination for Interactive Gaussian Splatting Scenes in Real Time"
  "IEEE TVCG 32(7), 6919-6931"
  2026
  "10.1109/TVCG.2026.3689199"
  "hybrid Gaussian and mesh approximate dynamic GI, stochastic tracing and caches; reported device-specific results not DASHI evidence"


generalizedRay2024 : Sources.SourceReference
generalizedRay2024 = Sources.sourceReference
  "Shlomi Steinberg; Ravi Ramamoorthi; Benedikt Bitterli; Eugene d'Eon; Ling-Qi Yan; Matt Pharr"
  "A Generalized Ray Formulation For Wave-Optical Light Transport"
  "ACM Transactions on Graphics 43(6), article 241"
  2024
  "10.1145/3687902"
  "backward weakly-local wave-optical observer queries; not implemented by the finite DASHI chart"

waveTracing2026 : Sources.SourceReference
waveTracing2026 = Sources.sourceReference
  "Shlomi Steinberg; Matt Pharr"
  "Wave Tracing: Generalizing The Path Integral To Wave Optics"
  "Computer Graphics Forum / Eurographics"
  2026
  "https://research.nvidia.com/labs/rtr/publication/steinberg2026pathintegral/"
  "bilinear interference and region-to-region elliptical cone acquisition; direct comparator, not reproduced"
