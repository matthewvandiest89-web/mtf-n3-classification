/-
Computation C1: a cheap form of the frontier-cover check.  Instead of testing `t ∈ F` for lists
`t` (expensive in the kernel), the search tests membership of the number `encL t` (base 4096) in
a list of numbers; `encL` is injective on lists of length 12 with entries `< 4096`.
-/
import ZoomN3.C1Search

namespace ZoomN3

/-- base-4096 code of a list -/
def encL : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 4096 * encL l

/-- length 12, all entries `< 4096` -/
def okL (t : List ℕ) : Bool := t.length == 12 && t.all (· < 4096)

theorem encL_inj : ∀ l l' : List ℕ, l.length = l'.length → (∀ x ∈ l, x < 4096) →
    (∀ x ∈ l', x < 4096) → encL l = encL l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: l, y :: l', h, hl, hl', he => by
    simp only [encL] at he
    have hx := hl x (by simp)
    have hy := hl' y (by simp)
    have h1 : x = y := by omega
    have h2 : encL l = encL l' := by omega
    rw [h1, encL_inj l l' (by simpa using h) (fun z hz => hl z (by simp [hz]))
      (fun z hz => hl' z (by simp [hz])) h2]

theorem okL_spec {t : List ℕ} (h : okL t = true) : t.length = 12 ∧ ∀ x ∈ t, x < 4096 := by
  simp only [okL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- splitting the search at a frontier `F`, given by its codes -/
theorem c1dfs_split' {Rr : List (List ℕ)} {certs : List (ℕ × List ℕ)} {f k v : ℕ} {s : List ℕ}
    (F : List (List ℕ)) (codes : List ℕ) (hc : F.map encL = codes) (hF : F.all okL = true)
    (h1 : c1gen (fun t => okL t && codes.contains (encL t)) f v s = true)
    (h2 : F.all (c1dfs Rr certs k (v + f)) = true) : c1dfs Rr certs (f + k) v s = true := by
  refine c1dfs_split F (c1gen_mono (fun t ht => ?_) f v s h1) h2
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    ← hc, List.mem_map] at ht
  obtain ⟨hok, u, hu, he⟩ := ht
  have hu' := okL_spec (List.all_eq_true.mp hF u hu)
  have ht' := okL_spec hok
  have : u = t := encL_inj u t (by omega) hu'.2 ht'.2 he
  subst this
  simpa using hu

end ZoomN3
