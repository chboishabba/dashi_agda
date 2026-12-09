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


-- Learned material and relighting source lineage, not proofs of trained models.

gaussianMaterials2018 : Sources.SourceReference
gaussianMaterials2018 = Sources.sourceReference
  "Károly Zsolnai-Fehér; Peter Wonka; Michael Wimmer"
  "Gaussian Material Synthesis"
  "ACM TOG / SIGGRAPH"
  2018
  "10.1145/3197517.3201307"
  "Gaussian process preference regression, CNN preview prediction, local 2D GPLVM material exploration; not arbitrary scene transport"

nerfactor2021 : Sources.SourceReference
nerfactor2021 = Sources.sourceReference
  "Xiuming Zhang; Pratul P. Srinivasan; Boyang Deng; Paul Debevec; William T. Freeman; Jonathan T. Barron"
  "NeRFactor: Neural Factorization of Shape and Reflectance Under an Unknown Illumination"
  "ACM TOG"
  2021
  "10.1145/3478513.3480496"
  "Neural normals, visibility, albedo and BRDF factorization for relighting; inverse identifiability not guaranteed"

neuralPRT2022 : Sources.SourceReference
neuralPRT2022 = Sources.sourceReference
  "Gilles Rainer; Adrien Bousseau; Tobias Ritschel; George Drettakis"
  "Neural Precomputed Radiance Transfer"
  "Computer Graphics Forum"
  2022
  "10.1111/cgf.14480"
  "Small learned shaders conditioned on G-buffer and environment lighting for fixed scenes; not arbitrary geometry edits"

neuralAppearance2023 : Sources.SourceReference
neuralAppearance2023 = Sources.sourceReference
  "Tizian Zeltner; Fabrice Rousselle; Andrea Weidlich; Petrik Clarberg; Jan Novak; Benedikt Bitterli; Alex Evans; Tomas Davidovic; Simon Kallweit; Aaron Lefohn"
  "Real-Time Neural Appearance Models"
  "ACM TOG / SIGGRAPH"
  2023
  "https://arxiv.org/abs/2305.02678"
  "Hierarchical latent textures, reflectance decoder and learned importance sampling; not certified spectral passivity"

richerMaterials2026 : Sources.SourceReference
richerMaterials2026 = Sources.sourceReference
  "Yunchen Yu; Jacob Munkberg; Jon Hasselgren; Chris Cummings; Steve Marschner; Andrea Weidlich"
  "Toward Richer Material Generation via Procedural Data Enhancement"
  "SIGGRAPH 2026"
  2026
  "https://arxiv.org/abs/2606.14988"
  "Procedural enhancement and shared six-dimensional non-diffuse latent; not the six physical directional moments"

neuralCV2020 : Sources.SourceReference
neuralCV2020 = Sources.sourceReference
  "Thomas Müller; Fabrice Rousselle; Alexander Keller; Jan Novák"
  "Neural Control Variates"
  "ACM TOG / SIGGRAPH Asia"
  2020
  "10.1145/3414685.3417804"
  "Unbiased residual sampling under the original measure; cheap control integral and correct proposal support required"


bispectral2010 : Sources.SourceReference
bispectral2010 = Sources.sourceReference
  "Matthias B. Hullin et al."
  "Acquisition and analysis of bispectral bidirectional reflectance and reradiation distribution functions"
  "SIGGRAPH 2010"
  2010
  "10.1145/1833349.1778834"
  "Measured bispectral angular reradiation; wavelength conversion is established prior art"

spectralPBRT4 : Sources.SourceReference
spectralPBRT4 = Sources.sourceReference
  "Matt Pharr; Wenzel Jakob; Greg Humphreys"
  "Physically Based Rendering: From Theory to Implementation, fourth edition"
  "MIT Press"
  2023
  "https://www.pbr-book.org/4ed/Radiometry%2C_Spectra%2C_and_Color/Color"
  "Spectral transport and terminal colour projection; comparator, not DASHI novelty"


shannon1948 : Sources.SourceReference
shannon1948 = Sources.sourceReference
  "Claude E. Shannon"
  "A Mathematical Theory of Communication"
  "Bell System Technical Journal 27, 379–423 and 623–656"
  1948
  "10.1002/j.1538-7305.1948.tb01338.x"
  "Source entropy and noiseless coding; finite RGB alphabet size does not prove rendering work optimality"

cie1931Table : Sources.SourceReference
cie1931Table = Sources.sourceReference
  "International Commission on Illumination (CIE)"
  "CIE 1931 colour-matching functions, 2 degree observer"
  "CIE 018:2019, Table 6 (1 nm sampled data)"
  2019
  "https://www.cie.co.at/datatable/cie-1931-colour-matching-functions-2-degree-observer"
  "Reference for physical tristimulus integration; synthetic observer tests are not CIE calibration"


srgbDisplayStandard : Sources.SourceReference
srgbDisplayStandard = Sources.sourceReference
  "International Electrotechnical Commission; World Wide Web Consortium"
  "IEC 61966-2-1 sRGB and CSS Color Module Level 4 sample colour conversion"
  "IEC standard; W3C CSS Color Module Level 4"
  1999
  "https://www.w3.org/TR/css-color-4/#color-conversion-code"
  "Established sRGB transfer and D65 conversion; clipped nearest-code Q40 threshold specialization is a DASHI consumer, not CSS gamut mapping or display certification"
