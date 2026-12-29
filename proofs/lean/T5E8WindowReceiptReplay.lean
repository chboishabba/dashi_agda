import T5E8WindowQuadraticCertificate

/- Johl Brown / DASHI. Literal values from the existing committed
   E8LiteralWindowThreeWay20261207.json, not synthetic certificates.
   The kernel-facing checks are source-written and not yet executed. -/
namespace DASHI.T5E8WindowReceiptReplay
open DASHI.T5E8WindowQuadraticCertificate
open DASHI.T5E8WindowThreeWay
open DASHI.T5E8LiteralWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

-- zero
def receipt0Y : V := ![⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩]
def receipt0U : V := ![⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩]
theorem receipt0 : StrictWindow (read receipt0Y) :=
  strict_sound receipt0Y receipt0U ⟨(4 : ℚ) / 1, (0 : ℚ) / 1⟩ (by decide)

-- original shell orbit 0
def receipt1Y : V := ![⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩]
def receipt1U : V := ![⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩]
theorem receipt1 : StrictWindow (read receipt1Y) :=
  strict_sound receipt1Y receipt1U ⟨(20 : ℚ) / 5, (-8 : ℚ) / 5⟩ (by decide)

-- negative orbit 0
def receipt2Y : V := ![⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩]
def receipt2U : V := ![⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩]
theorem receipt2 : StrictWindow (read receipt2Y) :=
  strict_sound receipt2Y receipt2U ⟨(20 : ℚ) / 5, (-8 : ℚ) / 5⟩ (by decide)

-- original shell orbit 1
def receipt3Y : V := ![⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩]
def receipt3R : Fin 5 → Fin 240 := ![1,13,39,59,75]
def receipt3W : Fin 5 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt3 : ¬ Window (read receipt3Y) :=
  outside_sound receipt3Y receipt3R receipt3W (by decide) (by decide)

-- negative orbit 1
def receipt4Y : V := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩]
def receipt4R : Fin 5 → Fin 240 := ![2,14,36,56,72]
def receipt4W : Fin 5 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt4 : ¬ Window (read receipt4Y) :=
  outside_sound receipt4Y receipt4R receipt4W (by decide) (by decide)

-- original shell orbit 2
def receipt5Y : V := ![⟨(-5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 5, (3 : ℚ) / 5⟩]
def receipt5R : Fin 5 → Fin 240 := ![10,51,109,150,164]
def receipt5W : Fin 5 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 1, (1 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt5 : ¬ Window (read receipt5Y) :=
  outside_sound receipt5Y receipt5R receipt5W (by decide) (by decide)

-- negative orbit 2
def receipt6Y : V := ![⟨(5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 5, (-3 : ℚ) / 5⟩]
def receipt6R : Fin 5 → Fin 240 := ![48,53,110,177,185]
def receipt6W : Fin 5 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (-1 : ℚ) / 2⟩, ⟨(-1 : ℚ) / 1, (1 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩]
theorem receipt6 : ¬ Window (read receipt6Y) :=
  outside_sound receipt6Y receipt6R receipt6W (by decide) (by decide)

-- original shell orbit 3
def receipt7Y : V := ![⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (3 : ℚ) / 5⟩]
def receipt7R : Fin 3 → Fin 240 := ![15,25,39]
def receipt7W : Fin 3 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt7 : ¬ Window (read receipt7Y) :=
  outside_sound receipt7Y receipt7R receipt7W (by decide) (by decide)

-- negative orbit 3
def receipt8Y : V := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-3 : ℚ) / 5⟩]
def receipt8R : Fin 3 → Fin 240 := ![12,26,36]
def receipt8W : Fin 3 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt8 : ¬ Window (read receipt8Y) :=
  outside_sound receipt8Y receipt8R receipt8W (by decide) (by decide)

-- original shell orbit 4
def receipt9Y : V := ![⟨(-5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(-5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (1 : ℚ) / 10⟩]
def receipt9R : Fin 4 → Fin 240 := ![9,13,15,31]
def receipt9W : Fin 4 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩]
theorem receipt9 : ¬ Window (read receipt9Y) :=
  outside_sound receipt9Y receipt9R receipt9W (by decide) (by decide)

-- negative orbit 4
def receipt10Y : V := ![⟨(5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(1 : ℚ) / 2, (-1 : ℚ) / 2⟩, ⟨(-3 : ℚ) / 2, (-1 : ℚ) / 2⟩, ⟨(5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-1 : ℚ) / 10⟩]
def receipt10R : Fin 4 → Fin 240 := ![8,12,14,28]
def receipt10W : Fin 4 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-1 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩]
theorem receipt10 : ¬ Window (read receipt10Y) :=
  outside_sound receipt10Y receipt10R receipt10W (by decide) (by decide)

-- original shell orbit 5
def receipt11Y : V := ![⟨(-3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩]
def receipt11U : V := ![⟨(-3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (3 : ℚ) / 10⟩]
theorem receipt11 : StrictWindow (read receipt11Y) :=
  strict_sound receipt11Y receipt11U ⟨(0 : ℚ) / 5, (4 : ℚ) / 5⟩ (by decide)

-- negative orbit 5
def receipt12Y : V := ![⟨(3 : ℚ) / 2, (-1 : ℚ) / 2⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩]
def receipt12U : V := ![⟨(3 : ℚ) / 2, (-1 : ℚ) / 2⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (-3 : ℚ) / 10⟩]
theorem receipt12 : StrictWindow (read receipt12Y) :=
  strict_sound receipt12Y receipt12U ⟨(0 : ℚ) / 5, (4 : ℚ) / 5⟩ (by decide)

-- original shell orbit 6
def receipt13Y : V := ![⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (1 : ℚ) / 5⟩]
def receipt13R : Fin 4 → Fin 240 := ![9,18,20,39]
def receipt13W : Fin 4 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt13 : ¬ Window (read receipt13Y) :=
  outside_sound receipt13Y receipt13R receipt13W (by decide) (by decide)

-- negative orbit 6
def receipt14Y : V := ![⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩, ⟨(-5 : ℚ) / 5, (-2 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(5 : ℚ) / 5, (2 : ℚ) / 5⟩, ⟨(0 : ℚ) / 5, (-1 : ℚ) / 5⟩]
def receipt14R : Fin 5 → Fin 240 := ![2,4,19,21,36]
def receipt14W : Fin 5 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(2 : ℚ) / 1, (1 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt14 : ¬ Window (read receipt14Y) :=
  outside_sound receipt14Y receipt14R receipt14W (by decide) (by decide)

-- exposed Table II point
def receipt15Y : V := ![⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 10, (3 : ℚ) / 10⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 10, (3 : ℚ) / 10⟩]
def receipt15U : V := ![⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩]
def receipt15R : Fin 2 → Fin 240 := ![1,99]
def receipt15W : Fin 2 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt15 : RadialBoundary (read receipt15Y) :=
  boundary_sound receipt15Y receipt15U receipt15R receipt15W (by decide) (by decide) (by decide)

-- antipodal boundary
def receipt16Y : V := ![⟨(5 : ℚ) / 10, (1 : ℚ) / 10⟩, ⟨(-5 : ℚ) / 10, (-1 : ℚ) / 10⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-5 : ℚ) / 10, (-3 : ℚ) / 10⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-5 : ℚ) / 10, (-3 : ℚ) / 10⟩]
def receipt16U : V := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(-1 : ℚ) / 1, (0 : ℚ) / 1⟩]
def receipt16R : Fin 2 → Fin 240 := ![2,96]
def receipt16W : Fin 2 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt16 : RadialBoundary (read receipt16Y) :=
  boundary_sound receipt16Y receipt16U receipt16R receipt16W (by decide) (by decide) (by decide)

-- inside radial 2
def receipt17Y : V := ![⟨(-5 : ℚ) / 20, (-1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 20, (1 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 20, (3 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 20, (3 : ℚ) / 20⟩]
def receipt17U : V := ![⟨(-5 : ℚ) / 20, (-1 : ℚ) / 20⟩, ⟨(5 : ℚ) / 20, (1 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 20, (3 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5 : ℚ) / 20, (3 : ℚ) / 20⟩]
theorem receipt17 : StrictWindow (read receipt17Y) :=
  strict_sound receipt17Y receipt17U ⟨(15 : ℚ) / 5, (-3 : ℚ) / 5⟩ (by decide)

-- outside radial 2
def receipt18Y : V := ![⟨(-15 : ℚ) / 20, (-3 : ℚ) / 20⟩, ⟨(15 : ℚ) / 20, (3 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(15 : ℚ) / 20, (9 : ℚ) / 20⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(15 : ℚ) / 20, (9 : ℚ) / 20⟩]
def receipt18R : Fin 3 → Fin 240 := ![2,25,39]
def receipt18W : Fin 3 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩, ⟨(3 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt18 : ¬ Window (read receipt18Y) :=
  outside_sound receipt18Y receipt18R receipt18W (by decide) (by decide)

-- inside radial 16
def receipt19Y : V := ![⟨(-15 : ℚ) / 32, (-3 : ℚ) / 32⟩, ⟨(15 : ℚ) / 32, (3 : ℚ) / 32⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(15 : ℚ) / 32, (9 : ℚ) / 32⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(15 : ℚ) / 32, (9 : ℚ) / 32⟩]
def receipt19U : V := ![⟨(-100 : ℚ) / 80, (9 : ℚ) / 80⟩, ⟨(15 : ℚ) / 32, (3 : ℚ) / 32⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(295 : ℚ) / 320, (11 : ℚ) / 320⟩, ⟨(145 : ℚ) / 320, (-79 : ℚ) / 320⟩, ⟨(145 : ℚ) / 320, (-79 : ℚ) / 320⟩, ⟨(295 : ℚ) / 320, (11 : ℚ) / 320⟩]
theorem receipt19 : StrictWindow (read receipt19Y) :=
  strict_sound receipt19Y receipt19U ⟨(25 : ℚ) / 80, (-11 : ℚ) / 80⟩ (by decide)

-- outside radial 16
def receipt20Y : V := ![⟨(-85 : ℚ) / 160, (-17 : ℚ) / 160⟩, ⟨(85 : ℚ) / 160, (17 : ℚ) / 160⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(85 : ℚ) / 160, (51 : ℚ) / 160⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(85 : ℚ) / 160, (51 : ℚ) / 160⟩]
def receipt20R : Fin 2 → Fin 240 := ![1,99]
def receipt20W : Fin 2 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt20 : ¬ Window (read receipt20Y) :=
  outside_sound receipt20Y receipt20R receipt20W (by decide) (by decide)

-- inside radial 1024
def receipt21Y : V := ![⟨(-5115 : ℚ) / 10240, (-1023 : ℚ) / 10240⟩, ⟨(5115 : ℚ) / 10240, (1023 : ℚ) / 10240⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5115 : ℚ) / 10240, (3069 : ℚ) / 10240⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(5115 : ℚ) / 10240, (3069 : ℚ) / 10240⟩]
def receipt21U : V := ![⟨(-4095 : ℚ) / 4096, (1 : ℚ) / 4096⟩, ⟨(4091 : ℚ) / 4096, (-1 : ℚ) / 4096⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(4095 : ℚ) / 4096, (-1 : ℚ) / 4096⟩, ⟨(1 : ℚ) / 4096, (-1 : ℚ) / 4096⟩, ⟨(1 : ℚ) / 4096, (-1 : ℚ) / 4096⟩, ⟨(4095 : ℚ) / 4096, (-1 : ℚ) / 4096⟩]
theorem receipt21 : StrictWindow (read receipt21Y) :=
  strict_sound receipt21Y receipt21U ⟨(1 : ℚ) / 1024, (1 : ℚ) / 1024⟩ (by decide)

-- outside radial 1024
def receipt22Y : V := ![⟨(-1025 : ℚ) / 2048, (-205 : ℚ) / 2048⟩, ⟨(1025 : ℚ) / 2048, (205 : ℚ) / 2048⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1025 : ℚ) / 2048, (615 : ℚ) / 2048⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1025 : ℚ) / 2048, (615 : ℚ) / 2048⟩]
def receipt22R : Fin 2 → Fin 240 := ![1,99]
def receipt22W : Fin 2 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt22 : ¬ Window (read receipt22Y) :=
  outside_sound receipt22Y receipt22R receipt22W (by decide) (by decide)

-- inside radial 65536
def receipt23Y : V := ![⟨(-65535 : ℚ) / 131072, (-13107 : ℚ) / 131072⟩, ⟨(65535 : ℚ) / 131072, (13107 : ℚ) / 131072⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(65535 : ℚ) / 131072, (39321 : ℚ) / 131072⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(65535 : ℚ) / 131072, (39321 : ℚ) / 131072⟩]
def receipt23U : V := ![⟨(-262143 : ℚ) / 262144, (1 : ℚ) / 262144⟩, ⟨(262139 : ℚ) / 262144, (-1 : ℚ) / 262144⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(262143 : ℚ) / 262144, (-1 : ℚ) / 262144⟩, ⟨(1 : ℚ) / 262144, (-1 : ℚ) / 262144⟩, ⟨(1 : ℚ) / 262144, (-1 : ℚ) / 262144⟩, ⟨(262143 : ℚ) / 262144, (-1 : ℚ) / 262144⟩]
theorem receipt23 : StrictWindow (read receipt23Y) :=
  strict_sound receipt23Y receipt23U ⟨(1 : ℚ) / 65536, (1 : ℚ) / 65536⟩ (by decide)

-- outside radial 65536
def receipt24Y : V := ![⟨(-327685 : ℚ) / 655360, (-65537 : ℚ) / 655360⟩, ⟨(327685 : ℚ) / 655360, (65537 : ℚ) / 655360⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(327685 : ℚ) / 655360, (196611 : ℚ) / 655360⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(0 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(327685 : ℚ) / 655360, (196611 : ℚ) / 655360⟩]
def receipt24R : Fin 2 → Fin 240 := ![1,99]
def receipt24W : Fin 2 → Q5 := ![⟨(1 : ℚ) / 1, (0 : ℚ) / 1⟩, ⟨(1 : ℚ) / 2, (1 : ℚ) / 2⟩]
theorem receipt24 : ¬ Window (read receipt24Y) :=
  outside_sound receipt24Y receipt24R receipt24W (by decide) (by decide)

end DASHI.T5E8WindowReceiptReplay
