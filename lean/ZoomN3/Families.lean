/-
The graph families of paper §§2–3 as explicit Lean definitions (graphs on `Fin n`).
-/
import ZoomN3.Cert

namespace ZoomN3

/-! ### Andrásfai graphs `Γ_k` : `ℤ/(3k−1)`, `i ∼ j` iff `i − j ∈ {k, …, 2k−1}` -/

def andrasfaiB (k : ℕ) (i j : ℕ) : Bool :=
  Nat.ble k ((j + (3 * k - 1) - i) % (3 * k - 1)) &&
    Nat.ble ((j + (3 * k - 1) - i) % (3 * k - 1)) (2 * k - 1)

/-- The Andrásfai graph `Γ_k` on `Fin (3k − 1)`.  (`bgraph` symmetrises; `andrasfai_adj` in
`Basic.lean` shows that for `k ≥ 1` nothing is added by that.) -/
def andrasfai (k : ℕ) : SimpleGraph (Fin (3 * k - 1)) := bgraph (3 * k - 1) (andrasfaiB k)

/-! ### Vega graphs (paper Definition 2.9; `computations/families.py: vega`) -/

def pairIn (l : List (ℕ × ℕ)) (p q : ℕ) : Bool := l.any fun e => e.1 == p && e.2 == q

/-- Local indices: hexagon `a v c u b w` = 0..5, `x` = 6, `y` = 7. -/
def vegaTop : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),   -- hexagon a v c u b w
   (6, 0), (6, 4), (6, 2),                           -- x ~ a, b, c
   (7, 3), (7, 1), (7, 5),                           -- y ~ u, v, w
   (6, 7)]

/-- `Υ_i^{00}` on `3i − 1 + 8` vertices: first `Γ_i`, then `a v c u b w x y`. -/
def vega00B (i : ℕ) (p q : ℕ) : Bool :=
  let n0 := 3 * i - 1
  if q < n0 then andrasfaiB i p q && Nat.blt p n0
  else if p < n0 then
    let h := q - n0
    ((h == 0 || h == 3) && Nat.blt p i) ||                           -- a, u ~ red
    ((h == 4 || h == 1) && Nat.ble i p && Nat.blt p (2 * i)) ||      -- b, v ~ green
    ((h == 2 || h == 5) && Nat.ble (2 * i) p)                        -- c, w ~ blue
  else pairIn vegaTop (p - n0) (q - n0)

/-- The vertices of `Υ_i^{00}` kept in `Υ_i^{μν}`: `μ` deletes `y`, `ν` deletes `2i − 1`. -/
def vegaKeep (i : ℕ) (μ ν : Bool) : List ℕ :=
  (List.range (3 * i - 1 + 8)).filter fun v => !(μ && v == 3 * i - 1 + 7) && !(ν && v == 2 * i - 1)

/-- The Vega graph `Υ_i^{μν}`. -/
def vega (i : ℕ) (μ ν : Bool) : SimpleGraph (Fin (vegaKeep i μ ν).length) :=
  bgraph _ fun p q => vega00B i (lst (vegaKeep i μ ν) p) (lst (vegaKeep i μ ν) q)

/-! ### Fat word graphs (paper §3.2; `computations/families.py: fat_word_graph`) -/

/-- Vertices of a fat word graph. -/
inductive FWV where
  /-- `v^k_i`; `i = 0` is `a_k` -/
  | A (k i : ℕ)
  /-- `x^k_j`; `j = r_k + 1` is `u_k` -/
  | U (k j : ℕ)
  /-- port of class `k`, in group number `g`, with label `l` -/
  | P (k g l : ℕ)

/-- Edges (W1)–(W4), one direction; `bgraph` adds the other. -/
def fwAdj : FWV → FWV → Bool
  | .A k i, .U k' j => k != k' || Nat.ble j i                 -- (W1), (W2)
  | .P k _ l, .A k' i => k == k' && Nat.ble i l               -- (W3)
  | .P k _ l, .U k' j => k == k' && Nat.ble (l + 1) j         -- (W3)
  | .P k g _, .P k' g' _ => Nat.blt g g' && k' == k % 3 + 1   -- (W4)
  | _, _ => false

def sel3 (r : ℕ × ℕ × ℕ) (k : ℕ) : ℕ := if k == 1 then r.1 else if k == 2 then r.2.1 else r.2.2

/-- Vertex list: `a_1 a_2 a_3 u_1 u_2 u_3`, extras, ports in word order. -/
def fwVerts (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) : List FWV :=
  [.A 1 0, .A 2 0, .A 3 0, .U 1 (sel3 r 1 + 1), .U 2 (sel3 r 2 + 1), .U 3 (sel3 r 3 + 1)] ++
  ([1, 2, 3].flatMap fun k =>
    ((List.range (sel3 r k)).map fun i => FWV.A k (i + 1)) ++
    ((List.range (sel3 r k)).map fun j => FWV.U k (j + 1))) ++
  (groups.zipIdx.flatMap fun g => g.1.2.map fun l => FWV.P g.1.1 g.2 l)

def fwB (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) (i j : ℕ) : Bool :=
  fwAdj ((fwVerts r groups).getD i (.A 0 0)) ((fwVerts r groups).getD j (.A 0 0))

/-- The fat word graph with sizes `r` and word `groups` (list of (class, labels)). -/
def fatWord (r : ℕ × ℕ × ℕ) (groups : List (ℕ × List ℕ)) :
    SimpleGraph (Fin (fwVerts r groups).length) :=
  bgraph _ (fwB r groups)

/-! ### The six sporadic graphs, by their fat-word definitions (table of §1.2) -/

def L1w : List (ℕ × List ℕ) := [(3, [0]), (1, [0]), (2, [0]), (3, [1])]
def L2w : List (ℕ × List ℕ) := [(2, [0]), (3, [0, 1]), (1, [0]), (2, [0]), (3, [0])]
def L3w : List (ℕ × List ℕ) := [(3, [0, 1]), (1, [0]), (2, [0]), (3, [0, 1])]
def L4w : List (ℕ × List ℕ) := [(2, [0]), (3, [0, 1]), (1, [0]), (2, [0]), (3, [0, 1])]
def L5w : List (ℕ × List ℕ) := [(2, [0]), (3, [0, 1]), (1, [0]), (2, [0]), (3, [0, 1]), (1, [0])]
def L6w : List (ℕ × List ℕ) := [(1, [0]), (2, [0, 1]), (3, [0, 1]), (1, [0])]

def L1 := fatWord (0, 0, 1) L1w
def L2 := fatWord (0, 0, 1) L2w
def L3 := fatWord (0, 0, 1) L3w
def L4 := fatWord (0, 0, 1) L4w
def L5 := fatWord (0, 0, 1) L5w
def L6 := fatWord (0, 1, 1) L6w

/-! ### The two families -/

def F0120w (r : ℕ) : List (ℕ × List ℕ) := [(1, [0]), (2, [0]), (3, List.range (r + 1)), (1, [0])]
def F01201w (r : ℕ) : List (ℕ × List ℕ) :=
  [(1, [0]), (2, [0]), (3, List.range (r + 1)), (1, [0]), (2, [0])]
/-- The 3-colourable relative `F_r(120)` of Proposition 7.8 (not in the classification list). -/
def F120w (r : ℕ) : List (ℕ × List ℕ) := [(2, [0]), (3, List.range (r + 1)), (1, [0])]

/-- `F_r(0120)` (`3r + 10` vertices). -/
def F0120 (r : ℕ) := fatWord (0, 0, r) (F0120w r)
/-- `F_r(01201)` (`3r + 11` vertices). -/
def F01201 (r : ℕ) := fatWord (0, 0, r) (F01201w r)

/-! ### X16 -/

/-- Neighbourhoods in the Chvátal graph `R4`, followed by the four port types `T_1..T_4`. -/
def x16Types : List (List ℕ) :=
  [[1, 2, 3, 4], [0, 5, 6, 7], [0, 8, 9, 10], [0, 5, 8, 11], [0, 5, 6, 9], [1, 3, 4, 10],
   [1, 4, 8, 11], [1, 8, 9, 10], [2, 3, 6, 7], [2, 4, 7, 11], [2, 5, 7, 11], [3, 6, 9, 10],
   [0, 5, 7, 11], [0, 6, 9, 10], [1, 4, 8, 10], [2, 3, 4, 7]]

/-- `i ∼ j` for `j < 12`: `j ∈ T_i`; two new vertices: adjacent iff their types are disjoint. -/
def x16B (i j : ℕ) : Bool :=
  if j < 12 then (x16Types.getD i []).elem j
  else Nat.ble 12 i && (x16Types.getD i []).all fun t => !(x16Types.getD j []).elem t

def X16 : SimpleGraph (Fin 16) := bgraph 16 x16B

/-! ### graph6 -/

/-- Bit `k` of the graph6 payload; `codes` are the ASCII codes of the string (first = `n + 63`). -/
def g6bit (codes : List ℕ) (k : ℕ) : Bool :=
  Nat.testBit (codes.getD (k / 6 + 1) 63 - 63) (5 - k % 6)

def g6B (codes : List ℕ) (i j : ℕ) : Bool := Nat.blt i j && g6bit codes (j * (j - 1) / 2 + i)

/-- The graph with the given graph6 string (as list of ASCII codes; only `n ≤ 62`). -/
def g6graph (codes : List ℕ) : SimpleGraph (Fin (codes.headD 63 - 63)) := bgraph _ (g6B codes)

/-- The 15-vertex example of Corollary D, graph6 `N?Kuf?MwMWCPCTCXX_W`. -/
def G15codes : List ℕ := [78, 63, 75, 117, 102, 63, 77, 119, 77, 87, 67, 80, 67, 84, 67, 88, 88, 95, 87]
def G15 := g6graph G15codes

end ZoomN3
