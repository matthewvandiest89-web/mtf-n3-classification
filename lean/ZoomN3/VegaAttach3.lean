/-
The attachment lemma R2, part 3 (paper Appendix A.9; [LPR 4.29, 4.38–4.43] = paper
Lemma A.45, Claims A.39–A.44): Claims A38,
A39, A40, A41, A42, A43 and the attachment lemma A29.
-/
import ZoomN3.VegaAttach2

set_option linter.deprecated false

namespace ZoomN3

variable {V : Type} {H : SimpleGraph V}

section Attach4
variable {i : ℕ} {μ ν : Bool} (C : ACtx H i μ ν)
include C

theorem ACtx.e40 {f : ℕ → V} {q : V}
    (h : VTw H i μ ν f q (3 * i - 1 + 1) ∨ VTw H i μ ν f q (3 * i - 1 + 5) ∨
      VTw H i μ ν f q (3 * i - 1 + 6)) : ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  rcases h with h | h | h <;> exact ⟨_, by vval, h⟩

theorem ACtx.e39 {f : ℕ → V} {q : V}
    (h : VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 1) ∨
      VTw H i μ ν f q (3 * i - 1 + 5) ∨ VTw H i μ ν f q (3 * i - 1 + 6)) :
    ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  rcases h with h | h | h | h <;> exact ⟨_, by vval, h⟩

theorem ACtx.e42 {f : ℕ → V} {q : V}
    (h : VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 6)) :
    ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  rcases h with h | h <;> exact ⟨_, by vval, h⟩

/-- (T3*) for "a twin of some vertex" -/
theorem ACtx.lift {f : ℕ → V} (hf : VCopy H i μ ν f) {z : ℕ} {t q : V} (hz : VVal i μ ν z)
    (ht : VTw H i μ ν f t z) (h : ∃ s, VVal i μ ν s ∧ VTw H i μ ν (NG.repl f z t) q s) :
    ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, C.t3 hf hz hs ht h⟩

/-- the twin of `x` from `a, b, c` (and `y` by V16b) -/
theorem Xtw {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V} (ha : H.Adj q (f (3 * i - 1 + 0)))
    (hb : H.Adj q (f (3 * i - 1 + 4))) (hc : H.Adj q (f (3 * i - 1 + 2))) :
    VTw H i μ ν f q (3 * i - 1 + 6) :=
  twX C hf ha hb hc fun hμ => V16b C.tf C.cn C.D C.hi hf hμ ha hb hc

/-! ### A38 -/

/-- A38 for one colour: `q ∼ x`, `q ≁ u_φ` ⇒ `q` is a twin of `a_φ` (D_2 on `q x a_φ p u_φ z`,
A34–A37, T3*) -/
theorem A38_core {a' u' p0 : ℕ} (Cp : ℕ → Prop)
    (hCv : ∀ p, Cp p → VVal i μ ν p ∧ p < 3 * i - 1) (ha' : VVal i μ ν a') (hu' : VVal i μ ν u')
    (hxa : VA i (3 * i - 1 + 6) a') (hxu : ¬ VA i (3 * i - 1 + 6) u') (hp0 : Cp p0)
    (hap : VA i a' p0) (hpu : VA i p0 u') (hxa' : 3 * i - 1 + 6 ≠ a') (hua : u' ≠ a')
    (h37 : ∀ f', VCopy H i μ ν f' → ∀ q p, Cp p → H.Adj q (f' (3 * i - 1 + 6)) →
      H.Adj q (f' p) → VTw H i μ ν f' q a')
    (hcol : ∀ f', VCopy H i μ ν f' → ∀ q, H.Adj q (f' a') → H.Adj q (f' u') →
      ∃ p, Cp p ∧ VTw H i μ ν f' q p)
    {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V} (hx : H.Adj q (f (3 * i - 1 + 6)))
    (hu : ¬ H.Adj q (f u')) : VTw H i μ ν f q a' := by
  have hi := C.hi
  have hX : VVal i μ ν (3 * i - 1 + 6) := by vval
  have hne : q ≠ f u' := by
    rintro rfl
    exact hxu (VA_symm (((hf.ng hi).adj_iff C.tf hu' hX).mp hx))
  obtain ⟨z, hqz, huz⟩ := C.cn q (f u') hne hu
  obtain ⟨hp0v, hp0l⟩ := hCv p0 hp0
  obtain ⟨t, ht | ht⟩ := hexD2 C.D C.tf hx (hf _ _ hX ha' hxa) (hf _ _ ha' hp0v hap)
    (hf _ _ hp0v hu' hpu) huz hqz.symm
  · obtain ⟨p', hp', htw⟩ := hcol f hf t ht.2.1 ht.2.2
    obtain ⟨hp'v, hp'l⟩ := hCv p' hp'
    have := h37 _ (hf.rp hi htw) q p' hp' (rpA hx (by omega)) (rpE ht.1.symm)
    exact C.t3 hf hp'v ha' htw this
  · have htw := h37 f hf t p0 hp0 ht.1 ht.2.1
    have hf2 := hf.rp hi htw
    obtain ⟨p'', hp'', hz⟩ := hcol _ hf2 z (rpE ht.2.2.symm) (rpA huz.symm hua)
    obtain ⟨hp''v, hp''l⟩ := hCv p'' hp''
    have h3 := h37 _ (hf2.rp hi hz) q p'' hp'' (rpA (rpA hx hxa') (by omega)) (rpE hqz)
    exact C.t3 hf ha' ha' htw (C.t3 hf2 hp''v ha' hz h3)

section A38
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

theorem A38R (hx : H.Adj q (f (3 * i - 1 + 6))) (hu : ¬ H.Adj q (f (3 * i - 1 + 3))) :
    VTw H i μ ν f q (3 * i - 1 + 0) := by
  have hi := C.hi
  exact A38_core C (fun p => p < i) (p0 := 0)
    (fun p hp => ⟨VVal.mk (by omega) (by omega) (by omega), by omega⟩) (by vval) (by vval)
    (by vadj) (by vnadj) (show 0 < i by omega) (by vadj) (by vadj) (by omega) (by omega)
    (fun f' hf' q p hp hx hq => A37R C hf' hx hp hq) (fun f' hf' q ha hu => A34 C hf' ha hu)
    hf hx hu

theorem A38G (hx : H.Adj q (f (3 * i - 1 + 6))) (hv : ¬ H.Adj q (f (3 * i - 1 + 1))) :
    VTw H i μ ν f q (3 * i - 1 + 4) := by
  have hi := C.hi
  exact A38_core C (fun p => i ≤ p ∧ p < 2 * i ∧ VVal i μ ν p) (p0 := i)
    (fun p hp => ⟨hp.2.2, by omega⟩) (by vval) (by vval) (by vadj) (by vnadj)
    ⟨le_rfl, by omega, by vval⟩ (by vadj) (by vadj) (by omega) (by omega)
    (fun f' hf' q p hp hx hq => A37G' C hf' hx hp.1 hp.2.1 hp.2.2 hq)
    (fun f' hf' q hb hv => by
      obtain ⟨g, h1, h2, h3, h4⟩ := A36 C hf' hb hv
      exact ⟨g, ⟨h1, h2, h3⟩, h4⟩)
    hf hx hv

theorem A38B (hx : H.Adj q (f (3 * i - 1 + 6))) (hw : ¬ H.Adj q (f (3 * i - 1 + 5))) :
    VTw H i μ ν f q (3 * i - 1 + 2) := by
  have hi := C.hi
  exact A38_core C (fun p => 2 * i ≤ p ∧ p < 3 * i - 1) (p0 := 2 * i)
    (fun p hp => ⟨VVal.mk (by omega) (by omega) (by omega), hp.2⟩) (by vval) (by vval)
    (by vadj) (by vnadj) ⟨le_rfl, by omega⟩ (by vadj) (by vadj) (by omega) (by omega)
    (fun f' hf' q p hp hx hq => A37B' C hf' hx hp.1 hp.2 hq)
    (fun f' hf' q hc hw => by
      obtain ⟨β, h1, h2, h3⟩ := A35 C hf' hc hw
      exact ⟨β, ⟨h1, h2⟩, h3⟩)
    hf hx hw

/-- **A38** ([LPR 4.38]): `q ∼ x` ⇒ `q` is a twin of `a, b, c` or `y` -/
theorem A38 (hx : H.Adj q (f (3 * i - 1 + 6))) :
    VTw H i μ ν f q (3 * i - 1 + 0) ∨ VTw H i μ ν f q (3 * i - 1 + 4) ∨
      VTw H i μ ν f q (3 * i - 1 + 2) ∨ (μ = false ∧ VTw H i μ ν f q (3 * i - 1 + 7)) := by
  by_cases hu : H.Adj q (f (3 * i - 1 + 3))
  · by_cases hv : H.Adj q (f (3 * i - 1 + 1))
    · by_cases hw : H.Adj q (f (3 * i - 1 + 5))
      · exact Or.inr (Or.inr (Or.inr (Ytw C hf hu hv hw)))
      · exact Or.inr (Or.inr (Or.inl (A38B C hf hx hw)))
    · exact Or.inr (Or.inl (A38G C hf hx hv))
  · exact Or.inl (A38R C hf hx hu)

/-- **A39** ([LPR 4.39]): `μ = 0`, `q` adjacent to a twin `y′` of `y` ⇒ `q` is a twin of
`u, v, w` or `x` (A38 for `Ω(y′)^σ`) -/
theorem A39 (hμ : μ = false) {y' : V} (hy : VTw H i μ ν f y' (3 * i - 1 + 7)) (hq : H.Adj q y') :
    VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 1) ∨
      VTw H i μ ν f q (3 * i - 1 + 5) ∨ VTw H i μ ν f q (3 * i - 1 + 6) := by
  subst hμ
  have hi := C.hi
  have hf2 := hf.rp hi hy
  have hg := sig_iso hi ν
  have hx3 : H.Adj q ((NG.repl f (3 * i - 1 + 7) y' ∘ sig i) (3 * i - 1 + 6)) := by
    rw [Function.comp_apply, sig_T]; exact rpE hq
  have Y : VVal i false ν (3 * i - 1 + 7) := VVal.mkμ rfl (by omega) (by omega)
  rcases A38 C (hf2.comp hi hg) hx3 with h | h | h | ⟨-, h⟩
  · have := VTw.uncomp hi hg (by vval) h; rw [sig_T] at this
    exact Or.inl (C.t3 hf Y (by vval) hy this)
  · have := VTw.uncomp hi hg (by vval) h; rw [sig_T] at this
    exact Or.inr (Or.inl (C.t3 hf Y (by vval) hy this))
  · have := VTw.uncomp hi hg (by vval) h; rw [sig_T] at this
    exact Or.inr (Or.inr (Or.inl (C.t3 hf Y (by vval) hy this)))
  · have := VTw.uncomp hi hg Y h; rw [sig_T] at this
    exact Or.inr (Or.inr (Or.inr (C.t3 hf Y (by vval) hy this)))

/-- **A40** ([LPR 4.40]): `q ∼ a` and `q ∼ b` or `c` ⇒ `q` is a twin of `v, w` or `x` -/
theorem A40 (ha : H.Adj q (f (3 * i - 1 + 0)))
    (hbc : H.Adj q (f (3 * i - 1 + 4)) ∨ H.Adj q (f (3 * i - 1 + 2))) :
    VTw H i μ ν f q (3 * i - 1 + 1) ∨ VTw H i μ ν f q (3 * i - 1 + 5) ∨
      VTw H i μ ν f q (3 * i - 1 + 6) := by
  have hi := C.hi
  have hg := MV_R hi (μ := μ) (ν := ν) (j := 0) (by omega)
  by_cases hb : H.Adj q (f (3 * i - 1 + 4))
  · have key : (∃ c', VTw H i μ ν f c' (3 * i - 1 + 2) ∧ H.Adj q c') ∨
        (∃ d', VTw H i μ ν f d' (0 + 2 * i) ∧ H.Adj q d') := by
      rcases G9 C.tf C.cn C.D (hg.toM hf) (q := q) ha hb with h | h | ⟨b1', -, t1, -, q1, -⟩
      · exact Or.inl ⟨_, C.self hf (by vval), h⟩
      · exact Or.inr ⟨_, C.self hf (by vval), h⟩
      · refine Or.inl ⟨b1', ?_, q1⟩
        have sv : H.Adj b1' (f (3 * i - 1 + 1)) := t1.adj (p := 5) (by decide) (by decide)
        have su : H.Adj b1' (f (3 * i - 1 + 3)) := t1.adj (p := 9) (by decide) (by decide)
        have s2 : H.Adj b1' (f (0 + 2 * i)) := t1.adj (p := 10) (by decide) (by decide)
        rcases A30 C hf (Or.inl ⟨su, sv⟩) with h | h | h | ⟨-, h⟩
        · vex h su
        · vex h sv
        · exact h
        · vex h s2
    rcases key with ⟨c', hc', hqc⟩ | ⟨d', hd', hqd⟩
    · right; right
      exact C.t3 hf (by vval) (by vval) hc'
        (Xtw C (hf.rp hi hc') (rpA ha (by omega)) (rpA hb (by omega)) (rpE hqc))
    · have ha2 : H.Adj q (NG.repl f (0 + 2 * i) d' (3 * i - 1 + 0)) := rpA ha (by omega)
      rcases A32 C (hf.rp hi hd') (Or.inl ⟨ha2, rpA hb (by omega)⟩) (p := 0 + 2 * i) (by omega)
        (by vval) (rpE hqd) with h | h | h
      · exact absurd (VTw.va h (by vval) ha2) (by vnadj)
      · exact Or.inl (C.t3 hf (by vval) (by vval) hd' h)
      · exact Or.inr (Or.inl (C.t3 hf (by vval) (by vval) hd' h))
  · have hc := hbc.resolve_left hb
    obtain ⟨d', hd', hqd⟩ : ∃ d', VTw H i μ ν f d' (0 + i) ∧ H.Adj q d' := by
      rcases G9 C.tf C.cn C.D (hg.rot.toM hf) (q := q) ha hc with h | h | ⟨b1', -, t1, -, q1, -⟩
      · exact ⟨_, C.self hf (by vval), h⟩
      · exact absurd h hb
      · have s0 : H.Adj b1' (f 0) := t1.adj (p := 5) (by decide) (by decide)
        have s2 : H.Adj b1' (f (0 + 2 * i)) := t1.adj (p := 9) (by decide) (by decide)
        exact ⟨b1', A33B C hf (r := 0) (by omega) s0 s2, q1⟩
    have ha2 : H.Adj q (NG.repl f (0 + i) d' (3 * i - 1 + 0)) := rpA ha (by omega)
    rcases A32 C (hf.rp hi hd') (Or.inr (Or.inr ⟨ha2, rpA hc (by omega)⟩)) (p := 0 + i)
      (by omega) (by vval) (rpE hqd) with h | h | h
    · exact absurd (VTw.va h (by vval) ha2) (by vnadj)
    · exact Or.inl (C.t3 hf (by vval) (by vval) hd' h)
    · exact Or.inr (Or.inl (C.t3 hf (by vval) (by vval) hd' h))

end A38

/-! ### A41 – A43 -/

section A41
variable {f : ℕ → V} (hf : VCopy H i μ ν f) {q : V}
include hf

/-- **A41** ([LPR 4.41]): `q ∼ a` ⇒ `q` is a twin of a vertex of `Ω` -/
theorem A41 (ha : H.Adj q (f (3 * i - 1 + 0))) : ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  by_cases hu : H.Adj q (f (3 * i - 1 + 3))
  · obtain ⟨r, hr, h⟩ := A34 C hf ha hu
    exact ⟨r, by vval, h⟩
  have hne : q ≠ f (3 * i - 1 + 3) := by
    rintro rfl
    exact VCopy.nadj hi hf C.tf (p := 3 * i - 1 + 3) (q := 3 * i - 1 + 0) (by vval) (by vval)
      (by vnadj) ha
  obtain ⟨z, hqz, huz⟩ := C.cn q _ hne hu
  obtain ⟨t, ht | ht⟩ := hexD2 C.D C.tf (x2 := f (3 * i - 1 + 5)) (x3 := f (3 * i - 1 + 4)) ha
    (by vedge hf) (by vedge hf) (by vedge hf) huz hqz.symm
  · -- `t ∼ q, w, u`
    obtain ⟨tq, tw, tu⟩ := ht
    rcases A30 C hf (Or.inr (Or.inr ⟨tu, tw⟩)) with h | h | h | ⟨hμ, h⟩
    · vex h tu
    · exact C.lift hf (by vval) h (C.e40 (A40 C (hf.rp hi h) (rpA ha (by omega))
        (Or.inl (rpE tq.symm))))
    · vex h tw
    · exact C.e39 (A39 C hf hμ h tq.symm)
  · -- `t ∼ a, b, z`
    obtain ⟨ta, tb, tz⟩ := ht
    rcases A40 C hf ta (Or.inl tb) with h | h | h
    · vex h tb
    · -- `t` in the role of `w`
      have hf2 := hf.rp hi h
      have zu : H.Adj z (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 3)) := rpA huz.symm (by omega)
      have zw : H.Adj z (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 5)) := rpE tz.symm
      have qa : H.Adj q (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 0)) := rpA ha (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A30 C hf2 (Or.inr (Or.inr ⟨zu, zw⟩)) with h' | h' | h' | ⟨hμ, h'⟩
      · vex h' zu
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpA qa (by omega))
          (Or.inl (rpE hqz))))
      · vex h' zw
      · exact C.e39 (A39 C hf2 hμ h' hqz)
    · -- `t` in the role of `x`
      have hf2 := hf.rp hi h
      have zu : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 3)) := rpA huz.symm (by omega)
      have zx : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 6)) := rpE tz.symm
      have qa : H.Adj q (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 0)) := rpA ha (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A38 C hf2 zx with h' | h' | h' | ⟨hμ, h'⟩
      · vex h' zu
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpA qa (by omega))
          (Or.inl (rpE hqz))))
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpA qa (by omega))
          (Or.inr (rpE hqz))))
      · exact C.e39 (A39 C hf2 hμ h' hqz)

/-- **A42** ([LPR 4.42]): `q ∼ b, c` ⇒ `q` is a twin of `u` or `x` -/
theorem A42 (hb : H.Adj q (f (3 * i - 1 + 4))) (hc : H.Adj q (f (3 * i - 1 + 2))) :
    VTw H i μ ν f q (3 * i - 1 + 3) ∨ VTw H i μ ν f q (3 * i - 1 + 6) := by
  have hi := C.hi
  by_cases ha : H.Adj q (f (3 * i - 1 + 0))
  · obtain ⟨s, hs, h⟩ := A41 C hf ha
    have := onlyX hs (h.va (by vval) ha) (h.va (by vval) hb) (h.va (by vval) hc)
    subst this
    exact Or.inr h
  have hne : q ≠ f (3 * i - 1 + 0) := by
    rintro rfl
    exact VCopy.nadj hi hf C.tf (p := 3 * i - 1 + 0) (q := 3 * i - 1 + 4) (by vval) (by vval)
      (by vnadj) hb
  obtain ⟨z, hqz, haz⟩ := C.cn q _ hne ha
  obtain ⟨s, hs, hzs⟩ := A41 C hf (q := z) haz.symm
  have s1 := hzs.va (by vval) haz.symm
  have s2 : ¬ VA i s (3 * i - 1 + 4) := fun h => C.tf _ _ _ hqz ((hzs _ (by vval)).mpr h) hb
  have s3 : ¬ VA i s (3 * i - 1 + 2) := fun h => C.tf _ _ _ hqz ((hzs _ (by vval)).mpr h) hc
  have hsr : s < i := by
    rcases nbrA hs (VA_symm s1) with h | rfl | rfl | rfl
    · exact h
    · exact absurd (by vadj) s3
    · exact absurd (by vadj) s2
    · exact absurd (by vadj) s2
  have qz : H.Adj q (NG.repl f s z s) := rpE hqz
  rcases A32 C (hf.rp hi hzs) (Or.inr (Or.inl ⟨rpA hb (by omega), rpA hc (by omega)⟩)) (p := s)
    (by omega) hs qz with h | h | h
  · exact Or.inl (C.t3 hf hs (by vval) hzs h)
  · exact absurd (h.va hs qz) (by vnadj)
  · exact absurd (h.va hs qz) (by vnadj)

/-- **A43** ([LPR 4.43]), `q ∼ b` -/
theorem A43b (hb : H.Adj q (f (3 * i - 1 + 4))) : ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  by_cases hv : H.Adj q (f (3 * i - 1 + 1))
  · obtain ⟨g, -, -, hg, h⟩ := A36 C hf hb hv
    exact ⟨g, hg, h⟩
  have hne : q ≠ f (3 * i - 1 + 1) := by
    rintro rfl
    exact VCopy.nadj hi hf C.tf (p := 3 * i - 1 + 1) (q := 3 * i - 1 + 4) (by vval) (by vval)
      (by vnadj) hb
  obtain ⟨z, hqz, hvz⟩ := C.cn q _ hne hv
  obtain ⟨t, ht | ht⟩ := hexD2 C.D C.tf (x2 := f (3 * i - 1 + 5)) (x3 := f (3 * i - 1 + 0)) hb
    (by vedge hf) (by vedge hf) (by vedge hf) hvz hqz.symm
  · -- `t ∼ q, w, v`
    obtain ⟨tq, tw, tv⟩ := ht
    rcases A30 C hf (Or.inr (Or.inl ⟨tv, tw⟩)) with h | h | h | ⟨hμ, h⟩
    · exact C.lift hf (by vval) h (C.e40 (A40 C (hf.rp hi h) (rpE tq.symm)
        (Or.inl (rpA hb (by omega)))))
    · vex h tv
    · vex h tw
    · exact C.e39 (A39 C hf hμ h tq.symm)
  · -- `t ∼ b, a, z`
    obtain ⟨tb, ta, tz⟩ := ht
    rcases A40 C hf ta (Or.inl tb) with h | h | h
    · vex h tb
    · -- role `w`
      have hf2 := hf.rp hi h
      have zv : H.Adj z (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 1)) := rpA hvz.symm (by omega)
      have zw : H.Adj z (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 5)) := rpE tz.symm
      have qb : H.Adj q (NG.repl f (3 * i - 1 + 5) t (3 * i - 1 + 4)) := rpA hb (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A30 C hf2 (Or.inr (Or.inl ⟨zv, zw⟩)) with h' | h' | h' | ⟨hμ, h'⟩
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpE hqz)
          (Or.inl (rpA qb (by omega)))))
      · vex h' zv
      · vex h' zw
      · exact C.e39 (A39 C hf2 hμ h' hqz)
    · -- role `x`
      have hf2 := hf.rp hi h
      have zv : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 1)) := rpA hvz.symm (by omega)
      have zx : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 6)) := rpE tz.symm
      have qb : H.Adj q (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 4)) := rpA hb (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A38 C hf2 zx with h' | h' | h' | ⟨hμ, h'⟩
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpE hqz)
          (Or.inl (rpA qb (by omega)))))
      · vex h' zv
      · exact C.lift hf2 (by vval) h' (C.e42 (A42 C (hf2.rp hi h') (rpA qb (by omega))
          (rpE hqz)))
      · exact C.e39 (A39 C hf2 hμ h' hqz)

/-- **A43** ([LPR 4.43]), `q ∼ c` -/
theorem A43c (hc : H.Adj q (f (3 * i - 1 + 2))) : ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  by_cases hw : H.Adj q (f (3 * i - 1 + 5))
  · obtain ⟨β, h1, h2, h⟩ := A35 C hf hc hw
    exact ⟨β, by vval, h⟩
  have hne : q ≠ f (3 * i - 1 + 5) := by
    rintro rfl
    exact VCopy.nadj hi hf C.tf (p := 3 * i - 1 + 5) (q := 3 * i - 1 + 2) (by vval) (by vval)
      (by vnadj) hc
  obtain ⟨z, hqz, hwz⟩ := C.cn q _ hne hw
  obtain ⟨t, ht | ht⟩ := hexD2 C.D C.tf (x2 := f (3 * i - 1 + 1)) (x3 := f (3 * i - 1 + 0)) hc
    (by vedge hf) (by vedge hf) (by vedge hf) hwz hqz.symm
  · -- `t ∼ q, v, w`
    obtain ⟨tq, tv, tw⟩ := ht
    rcases A30 C hf (Or.inr (Or.inl ⟨tv, tw⟩)) with h | h | h | ⟨hμ, h⟩
    · exact C.lift hf (by vval) h (C.e40 (A40 C (hf.rp hi h) (rpE tq.symm)
        (Or.inr (rpA hc (by omega)))))
    · vex h tv
    · vex h tw
    · exact C.e39 (A39 C hf hμ h tq.symm)
  · -- `t ∼ c, a, z`
    obtain ⟨tc, ta, tz⟩ := ht
    rcases A40 C hf ta (Or.inr tc) with h | h | h
    · -- role `v`
      have hf2 := hf.rp hi h
      have zv : H.Adj z (NG.repl f (3 * i - 1 + 1) t (3 * i - 1 + 1)) := rpE tz.symm
      have zw : H.Adj z (NG.repl f (3 * i - 1 + 1) t (3 * i - 1 + 5)) := rpA hwz.symm (by omega)
      have qc : H.Adj q (NG.repl f (3 * i - 1 + 1) t (3 * i - 1 + 2)) := rpA hc (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A30 C hf2 (Or.inr (Or.inl ⟨zv, zw⟩)) with h' | h' | h' | ⟨hμ, h'⟩
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpE hqz)
          (Or.inr (rpA qc (by omega)))))
      · vex h' zv
      · vex h' zw
      · exact C.e39 (A39 C hf2 hμ h' hqz)
    · vex h tc
    · -- role `x`
      have hf2 := hf.rp hi h
      have zw : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 5)) := rpA hwz.symm (by omega)
      have zx : H.Adj z (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 6)) := rpE tz.symm
      have qc : H.Adj q (NG.repl f (3 * i - 1 + 6) t (3 * i - 1 + 2)) := rpA hc (by omega)
      refine C.lift hf (by vval) h ?_
      rcases A38 C hf2 zx with h' | h' | h' | ⟨hμ, h'⟩
      · exact C.lift hf2 (by vval) h' (C.e40 (A40 C (hf2.rp hi h') (rpE hqz)
          (Or.inr (rpA qc (by omega)))))
      · exact C.lift hf2 (by vval) h' (C.e42 (A42 C (hf2.rp hi h') (rpE hqz)
          (rpA qc (by omega))))
      · vex h' zw
      · exact C.e39 (A39 C hf2 hμ h' hqz)

/-- **Lemma A29** (attachment lemma, [LPR 4.29]; R2): (Max) ⇒ every vertex of `H` is a twin of a
vertex of `Ω` -/
theorem A29 (q : V) : ∃ s, VVal i μ ν s ∧ VTw H i μ ν f q s := by
  have hi := C.hi
  by_cases hq : q = f (3 * i - 1 + 6)
  · subst hq
    exact ⟨_, by vval, C.self hf (by vval)⟩
  by_cases hx : H.Adj q (f (3 * i - 1 + 6))
  · rcases A38 C hf hx with h | h | h | ⟨hμ, h⟩ <;> exact ⟨_, by vval', h⟩
  obtain ⟨z, hqz, hxz⟩ := C.cn q _ hq hx
  rcases A38 C hf (q := z) hxz.symm with h | h | h | ⟨hμ, h⟩
  · exact C.lift hf (by vval) h (A41 C (hf.rp hi h) (rpE hqz))
  · exact C.lift hf (by vval) h (A43b C (hf.rp hi h) (rpE hqz))
  · exact C.lift hf (by vval) h (A43c C (hf.rp hi h) (rpE hqz))
  · exact C.e39 (A39 C hf hμ h hqz)

end A41

end Attach4

end ZoomN3
