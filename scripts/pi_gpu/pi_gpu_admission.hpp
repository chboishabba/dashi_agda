#pragma once
// Explicitly distinguish local exhaustive comparison from a candidate
// which can be admitted only by the independent original-source replay.
// Neither policy confers proof-kernel acceptance.
enum class GPUAdmission { exhaustive, independentReplay };
