import AlmostSpecG2.Words
import AlmostSpecG2.Entropy

/-! # The measure layer: positive-mass languages, the measure centre, transfer of measures -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open MeasureTheory Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

lemma length_window (x : ℤ → α) (i : ℤ) (n : ℕ) : (window x i n).length = n := by
  simp [window]

lemma window_add (x : ℤ → α) (i : ℤ) (m n : ℕ) :
    window x i (m + n) = window x i m ++ window x (i + m) n := by
  simp only [window, List.ofFn_add]
  congr 1
  congr 1; funext k; simp only [Fin.val_natAdd]; push_cast; ring_nf

lemma iterate_shift_apply (k : ℕ) (x : ℤ → α) (j : ℤ) : (shift^[k] x) j = x (j + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; simp [shift]; ring_nf

lemma window_iterate (k : ℕ) (x : ℤ → α) (i : ℤ) (n : ℕ) :
    window (shift^[k] x) i n = window x (i + k) n := by
  simp only [window, iterate_shift_apply]; congr 1; funext j; congr 1; ring

/-- The set of points showing `w` at position `i` (with `n = |w|`). -/
def Wset (i : ℤ) (n : ℕ) (w : List α) : Set (ℤ → α) := {x | window x i n = w}

lemma measurableSet_Wset (i : ℤ) (n : ℕ) (w : List α) : MeasurableSet (Wset i n w) := by
  have hf : Measurable (fun x : ℤ → α => (fun k : Fin n => x (i + k))) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply _)
  have : Wset i n w = (fun x : ℤ → α => (fun k : Fin n => x (i + k))) ⁻¹'
      {f | List.ofFn f = w} := rfl
  rw [this]
  exact hf (Set.toFinite _).measurableSet

lemma cyl_eq (w : List α) : cyl w = Wset 0 w.length w := rfl

lemma measurableSet_cyl (w : List α) : MeasurableSet (cyl w) := measurableSet_Wset _ _ _

lemma measure_Wset {μ : Measure (ℤ → α)} (hμ : MeasurePreserving shift μ μ) (i : ℤ) (n : ℕ)
    (w : List α) : μ (Wset i n w) = μ (Wset 0 n w) := by
  have hpre : ∀ (k : ℕ) (j : ℤ), shift^[k] ⁻¹' Wset j n w = Wset (j + k) n w := by
    intro k j; ext x; simp [Wset, window_iterate]
  have hk : ∀ (k : ℕ) (j : ℤ), μ (Wset (j + k) n w) = μ (Wset j n w) := by
    intro k j
    rw [← hpre, (hμ.iterate k).measure_preimage (measurableSet_Wset _ _ _).nullMeasurableSet]
  have h1 := hk i.natAbs i
  have h2 : i + (i.natAbs : ℤ) = ((i + i.natAbs).toNat : ℕ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  have h3 := hk (i + i.natAbs).toNat 0
  rw [zero_add, ← h2] at h3
  rw [← h1, h3]

lemma measure_cyl_univ (μ : Measure (ℤ → α)) : μ (cyl ([] : List α)) = μ Set.univ := by
  congr 1; ext x; simp [cyl, window]

lemma window_one (x : ℤ → α) (i : ℤ) : window x i 1 = [x i] := by simp [window]

lemma window_mid {x : ℤ → α} {a u b : List α}
    (h : window x 0 (a ++ u ++ b).length = a ++ u ++ b) : window x a.length u.length = u := by
  simp only [List.length_append] at h
  rw [window_add, window_add] at h
  have h1 := (List.append_inj h (by simp [length_window])).1
  have h2 := (List.append_inj h1 (by simp [length_window])).2
  simpa using h2

/-- The words of positive mass for `μ`. -/
def PosLang (μ : Measure (ℤ → α)) : Set (List α) := {w | μ (cyl w) ≠ 0}

lemma posLang_isLang {μ : Measure (ℤ → α)} (hμ : MeasurePreserving shift μ μ) :
    IsLang (PosLang μ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w hw huw
    obtain ⟨a, b, rfl⟩ := huw
    intro hu
    apply hw
    refine measure_mono_null (fun x hx => ?_) (show μ (Wset a.length u.length u) = 0 by
      rw [measure_Wset hμ]; exact hu)
    exact window_mid hx
  · intro w hw
    by_contra hc
    push Not at hc
    apply hw
    rw [cyl_eq, ← measure_Wset hμ 1]
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null (fun a => not_not.mp (hc a)))
    simp only [Set.mem_iUnion]
    refine ⟨x 0, ?_⟩
    show window x 0 (x 0 :: w).length = x 0 :: w
    rw [List.length_cons, Nat.add_comm, window_add, window_one]
    simp only [Wset, Set.mem_ofPred_eq] at hx
    simp [hx]
  · intro w hw
    by_contra hc
    push Not at hc
    apply hw
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null (fun a => not_not.mp (hc a)))
    simp only [Set.mem_iUnion]
    refine ⟨x w.length, ?_⟩
    show window x 0 (w ++ [x w.length]).length = w ++ [x w.length]
    rw [List.length_append, window_add, List.length_singleton, window_one]
    have hx' : window x 0 w.length = w := hx
    simp [hx']

lemma posLang_full {μ : Measure (ℤ → α)} (hμ : MeasurePreserving shift μ μ) :
    μ (pts (PosLang μ))ᶜ = 0 := by
  have hsub : (pts (PosLang μ))ᶜ ⊆ ⋃ (i : ℤ) (n : ℕ) (f : Fin n → α),
      (if List.ofFn f ∈ PosLang μ then ∅ else Wset i n (List.ofFn f)) := by
    intro x hx
    simp only [pts, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨i, n, hin⟩ := hx
    simp only [Set.mem_iUnion]
    refine ⟨i, n, fun k => x (i + k), ?_⟩
    have : List.ofFn (fun k : Fin n => x (i + k)) = window x i n := rfl
    rw [this, if_neg hin]
    rfl
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun n =>
    measure_iUnion_null fun f => ?_)
  split_ifs with h
  · exact measure_empty
  · rw [measure_Wset hμ]
    simp only [PosLang, Set.mem_ofPred_eq, not_not] at h
    have : Wset 0 n (List.ofFn f) = cyl (List.ofFn f) := by rw [cyl_eq, List.length_ofFn]
    rw [this]; exact h

lemma posLang_sub_MC {L : Set (List α)} {μ : Measure (ℤ → α)} (hμ : IsInvProb L μ) :
    PosLang μ ⊆ MC L := fun _ hw => ⟨μ, hμ, hw⟩

lemma posLang_sub {L : Set (List α)} {μ : Measure (ℤ → α)} (hμ : IsInvProb L μ) :
    PosLang μ ⊆ L := by
  intro w hw
  by_contra hwL
  apply hw
  refine measure_mono_null (fun x hx => ?_) hμ.2.2
  intro hxL
  exact hwL (by have := hxL 0 w.length; rwa [show window x 0 w.length = w from hx] at this)

lemma MC_sub (L : Set (List α)) : MC L ⊆ L := by
  rintro w ⟨μ, hμ, hw⟩; exact posLang_sub hμ hw

lemma MC_isLang (L : Set (List α)) : IsLang (MC L) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u w ⟨μ, hμ, hw⟩ huw
    exact posLang_sub_MC hμ ((posLang_isLang hμ.2.1).factorial u w hw huw)
  · rintro w ⟨μ, hμ, hw⟩
    obtain ⟨a, ha⟩ := (posLang_isLang hμ.2.1).2.1 w hw
    exact ⟨a, posLang_sub_MC hμ ha⟩
  · rintro w ⟨μ, hμ, hw⟩
    obtain ⟨a, ha⟩ := (posLang_isLang hμ.2.1).2.2 w hw
    exact ⟨a, posLang_sub_MC hμ ha⟩

/-- Poincaré recurrence, in words: a word of positive mass returns. -/
lemma posLang_return {μ : Measure (ℤ → α)} [IsFiniteMeasure μ] (hμ : MeasurePreserving shift μ μ)
    {w : List α} (hw : w ∈ PosLang μ) : ∃ t, w ++ t ++ w ∈ PosLang μ := by
  obtain ⟨m, hm, hne⟩ := hμ.conservative.exists_gt_measure_inter_ne_zero
    (measurableSet_cyl w).nullMeasurableSet hw w.length
  by_contra hc
  push Not at hc
  apply hne
  have hsub : cyl w ∩ shift^[m] ⁻¹' cyl w ⊆
      ⋃ f : Fin (m - w.length) → α, cyl (w ++ List.ofFn f ++ w) := by
    rintro x ⟨hx1, hx2⟩
    have hx1' : window x 0 w.length = w := hx1
    have hx2' : window x m w.length = w := by
      have : window (shift^[m] x) 0 w.length = w := hx2
      rwa [window_iterate, zero_add] at this
    simp only [Set.mem_iUnion]
    refine ⟨fun k => x (w.length + k), ?_⟩
    show window x 0 (w ++ List.ofFn _ ++ w).length = _
    simp only [List.length_append, List.length_ofFn]
    rw [window_add, window_add, hx1']
    have e : (0 : ℤ) + ((w.length + (m - w.length) : ℕ) : ℤ) = m := by push_cast; omega
    rw [e, hx2']
    simp [window]
  refine measure_mono_null hsub (measure_iUnion_null fun f => ?_)
  have := hc (List.ofFn f)
  simpa [PosLang] using this

lemma posLang_copies {μ : Measure (ℤ → α)} [IsFiniteMeasure μ] (hμ : MeasurePreserving shift μ μ)
    {w : List α} (hw : w ∈ PosLang μ) : ∀ j, ∃ W ∈ PosLang μ, HasCopies w (j + 1) W
  | 0 => ⟨w, hw, [], [], by simp, trivial⟩
  | j + 1 => by
    obtain ⟨W, hW, hc⟩ := posLang_copies hμ hw j
    obtain ⟨t, ht⟩ := posLang_return hμ hW
    refine ⟨W ++ t ++ W, ht, ?_⟩
    have hc1 := hc
    obtain ⟨a, b, hab, -⟩ := hc1
    refine ⟨a, b ++ t ++ W, by rw [hab]; simp [List.append_assoc], ?_⟩
    simpa [List.append_assoc] using hc.prepend (b ++ t)

lemma MC_copies {L : Set (List α)} {w : List α} (hw : w ∈ MC L) (j : ℕ) :
    ∃ W ∈ MC L, HasCopies w (j + 1) W := by
  obtain ⟨μ, hμ, hpos⟩ := hw
  have := hμ.1
  obtain ⟨W, hW, hc⟩ := posLang_copies hμ.2.1 hpos j
  exact ⟨W, posLang_sub_MC hμ hW, hc⟩

/-- Almost specification with `m` mistakes plus recurrence (words with `m + 1` disjoint copies of
any given word) gives irreducibility. -/
lemma irreducible_of_AS {S : Set (List α)} (hS : Factorial S) {m : ℕ}
    (hAS : AlmostSpec (fun _ => m) S) (hcop : ∀ u ∈ S, ∃ U ∈ S, HasCopies u (m + 1) U) :
    Irreducible S := by
  intro u hu v hv
  obtain ⟨U, hU, hUc⟩ := hcop u hu
  obtain ⟨V, hV, hVc⟩ := hcop v hv
  obtain ⟨ws', hF, hflat⟩ := hAS [U, V] (by simp [hU, hV])
  obtain ⟨U', r1, ⟨-, hU'l, hU'h⟩, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hF
  obtain ⟨V', r2, ⟨-, hV'l, hV'h⟩, hr2, rfl⟩ := List.forall₂_cons_left_iff.mp hr1
  have hr2' : r2 = [] := List.forall₂_nil_left_iff.mp hr2
  subst hr2'
  obtain ⟨a, b, hab, -⟩ := copies_survive (m + 1) 1 m U U' (by omega) hUc hU'l hU'h
  obtain ⟨c, d, hcd, -⟩ := copies_survive (m + 1) 1 m V V' (by omega) hVc hV'l hV'h
  refine ⟨b ++ c, hS.mid (u := a) (w := d) ?_⟩
  have : [U', V'].flatten = U' ++ V' := by simp
  rw [this, hab, hcd] at hflat
  simpa [List.append_assoc] using hflat

lemma MC_irreducible {L : Set (List α)} {m : ℕ} (hAS : AlmostSpec (fun _ => m) (MC L)) :
    Irreducible (MC L) :=
  irreducible_of_AS (MC_isLang L).factorial hAS (fun u hu => MC_copies hu m)

lemma invProb_MC {L : Set (List α)} {μ : Measure (ℤ → α)} (hμ : IsInvProb L μ) :
    IsInvProb (MC L) μ := by
  refine ⟨hμ.1, hμ.2.1, measure_mono_null ?_ (posLang_full hμ.2.1)⟩
  refine Set.compl_subset_compl.mpr (fun x hx => ?_)
  have hx' : ∀ (i : ℤ) (n : ℕ), window x i n ∈ PosLang μ := hx
  exact fun i n => posLang_sub_MC hμ (hx' i n)

lemma invProb_of_MC {L : Set (List α)} {μ : Measure (ℤ → α)} (hμ : IsInvProb (MC L) μ) :
    IsInvProb L μ :=
  ⟨hμ.1, hμ.2.1, measure_mono_null (Set.compl_subset_compl.mpr
    (show pts (MC L) ⊆ pts L from fun x (hx : ∀ (i : ℤ) (n : ℕ), window x i n ∈ MC L) i n =>
      MC_sub L (hx i n))) hμ.2.2⟩

lemma nil_mem_MC {L : Set (List α)} {μ : Measure (ℤ → α)} (hμ : IsInvProb L μ) :
    ([] : List α) ∈ MC L := by
  refine ⟨μ, hμ, ?_⟩
  have := hμ.1
  rw [measure_cyl_univ, measure_univ]; exact one_ne_zero

lemma htop_MC (hvp : VariationalPrinciple α) {L : Set (List α)} (hL : IsLang L) (h0 : [] ∈ L) :
    htop (MC L) = htop L := by
  refine le_antisymm (htop_mono (MC_sub L)) ?_
  obtain ⟨μ, hμ, hh⟩ := (hvp L hL h0).2
  rw [← hh]
  exact (hvp (MC L) (MC_isLang L) (nil_mem_MC hμ)).1 μ (invProb_MC hμ)

lemma isMME_MC_iff (hvp : VariationalPrinciple α) {L : Set (List α)} (hL : IsLang L)
    (h0 : [] ∈ L) (μ : Measure (ℤ → α)) : IsMME (MC L) μ ↔ IsMME L μ := by
  rw [IsMME, IsMME, htop_MC hvp hL h0]
  exact ⟨fun h => ⟨invProb_of_MC h.1, h.2⟩, fun h => ⟨invProb_MC h.1, h.2⟩⟩

end AlmostSpecG2
