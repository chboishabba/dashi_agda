# Cryptids machine tables (Apache-2.0)

Copyright (c) 2026 Google LLC. Upstream: https://github.com/google-deepmind/cryptids/tree/7cc7c4dd4ff52ce04ebb6a3b98d99d6738b14197 . Maxence Faldor and Moritz Firsching with Gemini Argon; original Goldbach anonymous 2016 machine and Yijun Leng 25-state formalization, RH 120-state Joseph M. Shunia (arXiv:2609.30306). Retain all upstream attribution. Exact transition table bytes only, not imported Lean proofs. The Agda row translation is a DASHI integration, not an upstream theorem or priority claim.

| Vendored path | Upstream path | Git blob |
|---|---|---|
| goldbach_21.machine.txt | artifacts/goldbach_21/machine.txt | 172f7483d5a6c078a2f4c7600e5f1ad0ee7a4e67 |
| riemann_95.machine.txt | artifacts/riemann_95/machine.txt | d6f841a883bcf826d1fbdbd1c66497e072231c55 |
| LICENSE | LICENSE | d645695673349e3947e8e5ae42332d0ac3164cd7 |

The binary blank zero maps to T.zer, binary one to T.pos; neg is outside the binary alphabet. Upstream loader Cryptids/Machines.lean blob 647f42a1c3b2e4528d179f912c903bd2d46eb0c7 reads these exact tables. The source-level semantic equivalences are identified in the roadmap; no Lean proof bytes are copied. JMD's independent Goldbach FRACTRAN sources remain separate (PR #1214, AGPL).
