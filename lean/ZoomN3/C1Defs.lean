/-
The patterns `R0`–`R11` of `computations/order4.py` as graphs on `Fin 12` (data in
`CertsC1Data.lean`).
-/
import ZoomN3.CertsC1Data

namespace ZoomN3

/-- the pattern `R i` of `computations/order4.py` -/
def Rg (i : ℕ) : SimpleGraph (Fin 12) := bgraph 12 (rbit Rrows i)

instance (i : ℕ) : DecidableRel (Rg i).Adj := inferInstanceAs (DecidableRel (bgraph 12 _).Adj)

end ZoomN3
