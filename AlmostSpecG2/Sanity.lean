import AlmostSpecG2.Main
import AlmostSpecG2.MainG3

/-! # Sanity checks: the definitions are neither empty nor trivially satisfied

All examples are over the alphabet `Bool = {false, true}`.

* The full shift is a language with almost specification (even with no changes), irreducible,
  with an invariant probability measure (a point mass at a fixed point); so the hypotheses of
  the claims can hold and the measure centre is nonempty.
* The language of the two constant sequences is a language but does **not** have almost
  specification with two changes per word, and it is **not** entropy minimal.
* The language of one constant sequence is entropy minimal.
-/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2.Sanity

open MeasureTheory AlmostSpecG2

/-! ### The full shift -/

lemma full_isLang : IsLang (Set.univ : Set (List Bool)) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨false, trivial⟩, fun _ _ => ⟨false, trivial⟩⟩

lemma full_AS : AlmostSpec (fun _ => 0) (Set.univ : Set (List Bool)) := by
  intro ws _
  exact ⟨ws, List.forall₂_same.mpr (fun w _ => ⟨trivial, rfl, by simp⟩), trivial⟩

lemma full_AS2 : AlmostSpec (fun _ => 2) (Set.univ : Set (List Bool)) := by
  intro ws _
  exact ⟨ws, List.forall₂_same.mpr (fun w _ => ⟨trivial, rfl, by simp⟩), trivial⟩

lemma full_irreducible : Irreducible (Set.univ : Set (List Bool)) :=
  fun _ _ _ _ => ⟨[], trivial⟩

/-- The constant point `⋯ false false false ⋯`. -/
def zeroPt : ℤ → Bool := fun _ => false

lemma measurable_shift : Measurable (shift : (ℤ → Bool) → ℤ → Bool) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

lemma measurableSet_pts (L : Set (List Bool)) : MeasurableSet (pts L) := by
  have : pts L = ⋂ (i : ℤ) (n : ℕ), {x | window x i n ∈ L} := by ext; simp [pts]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  have hf : Measurable (fun x : ℤ → Bool => (fun k : Fin n => x (i + k))) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply _)
  exact hf (Set.toFinite {f : Fin n → Bool | List.ofFn f ∈ L}).measurableSet

lemma dirac_invProb (L : Set (List Bool)) (hL : zeroPt ∈ pts L) :
    IsInvProb L (Measure.dirac zeroPt) := by
  refine ⟨inferInstance, ⟨measurable_shift, ?_⟩, ?_⟩
  · rw [Measure.map_dirac' measurable_shift]; rfl
  · rw [Measure.dirac_apply' _ (measurableSet_pts L).compl]
    simp [hL]

/-- The full shift has a nonempty measure centre. -/
example : [false] ∈ MC (Set.univ : Set (List Bool)) := by
  refine ⟨Measure.dirac zeroPt, dirac_invProb _ (fun _ _ => trivial), ?_⟩
  rw [Measure.dirac_apply' _ (measurableSet_cyl _)]
  simp [cyl, window, zeroPt]

/-! ### Two constant sequences -/

/-- Words with all letters equal: the language of `{⋯000⋯, ⋯111⋯}`. -/
def Lconst : Set (List Bool) := {w | ∃ c, ∀ b ∈ w, b = c}

/-- Words with all letters `false`: the language of `{⋯000⋯}`. -/
def Lzero : Set (List Bool) := {w | ∀ b ∈ w, b = false}

lemma Lconst_isLang : IsLang Lconst := by
  refine ⟨fun u w ⟨c, hc⟩ huw => ⟨c, fun b hb => hc b (huw.subset hb)⟩, ?_, ?_⟩
  · rintro w ⟨c, hc⟩
    refine ⟨c, c, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with h | h
    · exact h
    · exact hc b h
  · rintro w ⟨c, hc⟩
    refine ⟨c, c, fun b hb => ?_⟩
    rcases List.mem_append.mp hb with h | h
    · exact hc b h
    · simpa using h

lemma Lzero_isLang : IsLang Lzero := by
  refine ⟨fun u w hw huw b hb => hw b (huw.subset hb), ?_, ?_⟩
  · intro w hw; exact ⟨false, fun b hb => by
      rcases List.mem_cons.mp hb with h | h
      · exact h
      · exact hw b h⟩
  · intro w hw; exact ⟨false, fun b hb => by
      rcases List.mem_append.mp hb with h | h
      · exact hw b h
      · simpa using h⟩

lemma mem_Lconst_iff {w : List Bool} : w ∈ Lconst ↔ ∃ c, w = List.replicate w.length c := by
  simp only [Lconst, Set.mem_ofPred_eq]
  exact exists_congr fun c => (List.eq_replicate_iff.trans (by simp)).symm

/-- The two constant sequences do not have almost specification with two changes per word. -/
theorem Lconst_not_AS : ¬ AlmostSpec (fun _ => 2) Lconst := by
  intro hAS
  obtain ⟨ws', hF, hflat⟩ := hAS [List.replicate 5 false, List.replicate 5 true]
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩)
  obtain ⟨u, r1, ⟨hu, hul, huh⟩, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hF
  obtain ⟨v, r2, ⟨hv, hvl, hvh⟩, hr2, rfl⟩ := List.forall₂_cons_left_iff.mp hr1
  rw [List.forall₂_nil_left_iff.mp hr2] at hflat
  simp only [List.length_replicate] at hul hvl
  obtain ⟨c, hc⟩ := mem_Lconst_iff.mp hu
  obtain ⟨d, hd⟩ := mem_Lconst_iff.mp hv
  rw [hul] at hc; rw [hvl] at hd
  subst hc; subst hd
  obtain ⟨e, he⟩ := hflat
  cases c <;> cases d <;> simp [ham] at huh hvh he

lemma count_Lzero (n : ℕ) : count Lzero n = 1 := by
  unfold count
  have : level Lzero n = {List.replicate n false} := by
    ext w
    simp only [level, Lzero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact List.eq_replicate_iff.mpr ⟨h2, h1⟩
    · rintro rfl; simp
  rw [this, Set.ncard_singleton]

lemma htop_Lzero : htop Lzero = 0 := by
  simp [htop, count_Lzero]

lemma count_Lconst_le (n : ℕ) : count Lconst n ≤ 2 := by
  unfold count
  have : level Lconst n ⊆ {List.replicate n false, List.replicate n true} := by
    rintro w ⟨hw, hl⟩
    obtain ⟨c, hc⟩ := mem_Lconst_iff.mp hw
    rw [hl] at hc
    cases c <;> simp [hc]
  refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by simp)

lemma htop_Lconst : htop Lconst = 0 := by
  refine le_antisymm ?_ (htop_nonneg _)
  by_contra hpos
  push Not at hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log 2 / htop Lconst)
  have h1 := htop_le Lconst (n := n + 1) (by omega)
  have hc : (count Lconst (n + 1) : ℝ) ≤ 2 := by exact_mod_cast count_Lconst_le (n + 1)
  have hc0 : (0 : ℝ) < count Lconst (n + 1) := by
    exact_mod_cast Lconst_isLang.count_pos ⟨false, by simp⟩ (n + 1)
  have h2 : Real.log (count Lconst (n + 1)) ≤ Real.log 2 := Real.log_le_log hc0 hc
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h3 : htop Lconst * ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 := by
    rw [le_div_iff₀ hn1] at h1; linarith
  rw [div_lt_iff₀ hpos] at hn
  push_cast at h3
  nlinarith

/-- The two constant sequences are not entropy minimal: one of them is a proper subshift of the
same (zero) entropy. -/
theorem Lconst_not_entropyMinimal : ¬ EntropyMinimal Lconst := by
  intro h
  have := h Lzero Lzero_isLang (by simp [Lzero]) (fun w hw => ⟨false, hw⟩) (by
    intro heq
    have : [true] ∈ Lzero := heq ▸ (⟨true, by simp⟩ : [true] ∈ Lconst)
    simp [Lzero] at this)
  rw [htop_Lzero, htop_Lconst] at this
  exact lt_irrefl _ this

/-- One constant sequence is entropy minimal (it has no nonempty proper subshift). -/
theorem Lzero_entropyMinimal : EntropyMinimal Lzero := by
  intro L' hL' h0 hsub hne
  exfalso
  apply hne
  refine Set.Subset.antisymm hsub (fun w hw => ?_)
  have hall : ∀ n, List.replicate n false ∈ L' := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      obtain ⟨a, ha⟩ := hL'.2.2 _ ih
      have : a = false := hsub ha a (by simp)
      subst this
      simpa [List.replicate_succ'] using ha
  have : w = List.replicate w.length false := List.eq_replicate_iff.mpr ⟨rfl, hw⟩
  rw [this]; exact hall _

/-! ### The junction property (added for the `g ≤ 3` extension)

* The full shift has `J(0,0)`, hence `J(1,m)` and `J(m,1)` for every `m`; together with the
  checks above, all hypotheses of Theorem 2 hold for it.
* The two constant sequences do **not** have `J(1,m)` (nor `J(m,1)`) for any `m`.
-/

lemma full_junction (a b : ℕ) : Junction a b (Set.univ : Set (List Bool)) :=
  fun c _ x _ => ⟨c, x, rfl, rfl, by simp, by simp, trivial⟩

example (m : ℕ) : IsLang (Set.univ : Set (List Bool)) ∧ ([] : List Bool) ∈ Set.univ ∧
    Irreducible (Set.univ : Set (List Bool)) ∧ Junction 1 m (Set.univ : Set (List Bool)) :=
  ⟨full_isLang, trivial, full_irreducible, full_junction 1 m⟩

lemma ham_replicate (n : ℕ) (a b : Bool) :
    ham (List.replicate n a) (List.replicate n b) = if a = b then 0 else n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, ham_cons, ih]
    split_ifs <;> omega

/-- The two constant sequences do not have the junction property `J(1,m)`, for any `m`. -/
theorem Lconst_not_junction (m : ℕ) : ¬ Junction 1 m Lconst := by
  intro hJ
  obtain ⟨c', x', hc'l, hx'l, hc'h, hx'h, hmem⟩ := hJ (List.replicate 2 false) ⟨false, by simp⟩
    (List.replicate (m + 1) true) ⟨true, by simp⟩
  obtain ⟨c, hc⟩ := mem_Lconst_iff.mp (Lconst_isLang.factorial.left hmem)
  obtain ⟨d, hd⟩ := mem_Lconst_iff.mp (Lconst_isLang.factorial.right hmem)
  simp only [List.length_replicate] at hc'l hx'l
  rw [hc'l] at hc; rw [hx'l] at hd
  subst hc; subst hd
  obtain ⟨e, he⟩ := hmem
  have h1 : c = e := he c (by simp)
  have h2 : d = e := he d (by simp)
  rw [ham_replicate] at hc'h hx'h
  cases c <;> cases d
  · simp at hx'h
  · exact absurd (h1.trans h2.symm) (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)
  · simp at hc'h

/-- The mirror statement: no `J(m,1)` either. -/
theorem Lconst_not_junction' (m : ℕ) : ¬ Junction m 1 Lconst := by
  intro hJ
  have h := revL_junction hJ
  have e : revL Lconst = Lconst := by
    ext w
    simp only [mem_revL, Lconst, Set.mem_ofPred_eq, List.mem_reverse]
  rw [e] at h
  exact Lconst_not_junction m h

end AlmostSpecG2.Sanity
