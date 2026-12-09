import AlmostSpecG2.Words

/-! # 3-separated subsets with linear loss (Pavlov, arXiv 1411.2077, Lemma codinglemma3)

Two checksums, `∑ e(w_i) mod 2q` and `∑ i·e(w_i) mod 2q(n+1)`, split the words of length `n`
into `4q²(n+1)` classes; two distinct words in one class differ in at least 3 places. -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma ham_ofFn {n : ℕ} (f g : Fin n → α) :
    ham (List.ofFn f) (List.ofFn g) = hammingDist f g := by
  induction n with
  | zero => simp [hammingDist]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, ham_cons, ih]
    simp only [hammingDist]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    split_ifs <;> simp_all [add_comm]

/-- The checksum lemma on functions `Fin n → α`. -/
lemma eq_of_checksum {n q : ℕ} (e : α → ℕ) (he : ∀ a, e a < q) (he_inj : Function.Injective e)
    {f g : Fin n → α}
    (h1 : (∑ i, (e (f i) : ℤ)) ≡ ∑ i, (e (g i) : ℤ) [ZMOD (2 * q)])
    (h2 : (∑ i : Fin n, ((i : ℕ) : ℤ) * e (f i)) ≡ ∑ i : Fin n, ((i : ℕ) : ℤ) * e (g i)
      [ZMOD (2 * q * (n + 1))])
    (hd : hammingDist f g ≤ 2) : f = g := by
  set δ : Fin n → ℤ := fun i => (e (f i) : ℤ) - e (g i) with hδ
  set D := Finset.univ.filter (fun i => f i ≠ g i) with hD
  have hδ0 : ∀ i, i ∉ D → δ i = 0 := by
    intro i hi
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hδ, hi]
  have hδne : ∀ i, i ∈ D → δ i ≠ 0 := by
    intro i hi h0
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply hi; apply he_inj; simp only [hδ] at h0; omega
  have hδb : ∀ i, |δ i| < q := by
    intro i; simp only [hδ]; have := he (f i); have := he (g i); rw [abs_lt]; constructor <;> omega
  have hs1 : (2 * (q : ℤ)) ∣ ∑ i ∈ D, δ i := by
    have := h1.symm.dvd
    rw [← Finset.sum_sub_distrib] at this
    rw [Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => hδ0 i hi)]
    simpa [hδ] using this
  have hs2 : (2 * (q : ℤ) * (n + 1)) ∣ ∑ i ∈ D, ((i : ℕ) : ℤ) * δ i := by
    have := h2.symm.dvd
    rw [← Finset.sum_sub_distrib] at this
    rw [Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by simp [hδ0 i hi])]
    have e2 : ∀ i : Fin n, ((i : ℕ) : ℤ) * δ i = ((i : ℕ) : ℤ) * e (f i) - ((i : ℕ) : ℤ) * e (g i) := by
      intro i; simp only [hδ]; ring
    simp only [e2]
    exact this
  have hcard : D.card ≤ 2 := hd
  by_contra hfg
  have hDne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hfg; funext i
    by_contra hi
    have : i ∈ D := by simp [hD, hi]
    rw [h] at this; simp at this
  have hq : 0 < q := by
    obtain ⟨i, -⟩ := hDne; exact lt_of_le_of_lt (Nat.zero_le _) (he (f i))
  rcases (show D.card = 1 ∨ D.card = 2 by
      have := Finset.card_pos.mpr hDne; omega) with hc | hc
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    rw [hk, Finset.sum_singleton] at hs1
    have : δ k = 0 := Int.eq_zero_of_abs_lt_dvd hs1 (by have := hδb k; omega)
    exact hδne k (by rw [hk]; simp) this
  · obtain ⟨k, l, hkl, hk⟩ := Finset.card_eq_two.mp hc
    rw [hk, Finset.sum_pair hkl] at hs1 hs2
    have hsum : δ k + δ l = 0 :=
      Int.eq_zero_of_abs_lt_dvd hs1 (by
        have := hδb k; have := hδb l
        rw [abs_lt] at *; constructor <;> omega)
    have hl : δ l = -δ k := by omega
    rw [hl] at hs2
    have hrw : ((k : ℕ) : ℤ) * δ k + ((l : ℕ) : ℤ) * -δ k = (((k : ℕ) : ℤ) - (l : ℕ)) * δ k := by ring
    rw [hrw] at hs2
    have hb : |(((k : ℕ) : ℤ) - (l : ℕ)) * δ k| < 2 * q * (n + 1) := by
      rw [abs_mul]
      have h1 : |((k : ℕ) : ℤ) - (l : ℕ)| ≤ n := by
        have := k.isLt; have := l.isLt; rw [abs_le]; constructor <;> omega
      have h2 := hδb k
      have h3 : |δ k| ≤ q := h2.le
      calc |((k : ℕ) : ℤ) - (l : ℕ)| * |δ k| ≤ n * q := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
        _ < 2 * q * (n + 1) := by nlinarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hs2 hb
    rcases mul_eq_zero.mp h0 with h | h
    · apply hkl; exact Fin.ext (by omega)
    · exact hδne k (by rw [hk]; simp) h

/-- **Pavlov's lemma.** Any finite set `W` of words of length `n` contains a 3-separated subset
`S` with `|W| ≤ |S| · 4 q² (n+1)`. -/
lemma exists_separated (W : Finset (List α)) (n : ℕ) (hW : ∀ w ∈ W, w.length = n)
    (hq : 0 < Fintype.card α) :
    ∃ S ⊆ W, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ ham x y) ∧
      W.card ≤ S.card * (4 * Fintype.card α ^ 2 * (n + 1)) := by
  set q := Fintype.card α
  have a0 : α := (Fintype.equivFin α).symm ⟨0, hq⟩
  set e : α → ℕ := fun a => (Fintype.equivFin α a : ℕ)
  have he : ∀ a, e a < q := fun a => (Fintype.equivFin α a).isLt
  have he_inj : Function.Injective e := fun a b h => (Fintype.equivFin α).injective (Fin.ext h)
  set toF : List α → Fin n → α := fun w i => w.getD i a0
  have hofFn : ∀ w ∈ W, List.ofFn (toF w) = w := by
    intro w hw
    apply List.ext_getElem (by simp [hW w hw])
    intro i h1 h2
    simp [toF, List.getElem?_eq_getElem h2]
  set cls : List α → ℤ × ℤ := fun w =>
    ((∑ i, (e (toF w i) : ℤ)) % (2 * q),
      (∑ i : Fin n, ((i : ℕ) : ℤ) * e (toF w i)) % (2 * q * (n + 1)))
  set t : Finset (ℤ × ℤ) := Finset.Ico 0 (2 * (q : ℤ)) ×ˢ Finset.Ico 0 (2 * (q : ℤ) * (n + 1))
  have hmaps : ∀ w ∈ W, cls w ∈ t := by
    intro w _
    have h2q : (0 : ℤ) < 2 * q := by positivity
    have h2qn : (0 : ℤ) < 2 * q * (n + 1) := by positivity
    simp only [t, cls, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ h2q.ne', Int.emod_lt_of_pos _ h2q⟩,
      ⟨Int.emod_nonneg _ h2qn.ne', Int.emod_lt_of_pos _ h2qn⟩⟩
  have htne : t.Nonempty := ⟨(0, 0), by simp [t]; exact hq⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image t (fun y => (W.filter (fun w => cls w = y)).card)
    htne
  refine ⟨W.filter (fun w => cls w = y), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx x' hx' hne
    by_contra hlt
    push Not at hlt
    simp only [Finset.mem_filter] at hx hx'
    have hc : cls x = cls x' := hx.2.trans hx'.2.symm
    simp only [cls, Prod.mk.injEq] at hc
    have hd : hammingDist (toF x) (toF x') ≤ 2 := by
      rw [← ham_ofFn, hofFn x hx.1, hofFn x' hx'.1]; omega
    have := eq_of_checksum e he he_inj hc.1 hc.2 hd
    apply hne
    rw [← hofFn x hx.1, ← hofFn x' hx'.1, this]
  · rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ b ∈ t, (W.filter (fun w => cls w = b)).card
        ≤ ∑ b ∈ t, (W.filter (fun w => cls w = y)).card := Finset.sum_le_sum (fun b hb => hmax b hb)
      _ = t.card * (W.filter (fun w => cls w = y)).card := by simp
      _ = _ := by
        rw [mul_comm]; congr 1
        simp only [t, Finset.card_product, Int.card_Ico, sub_zero]
        have : (2 * (q : ℤ) * (n + 1)).toNat = 2 * q * (n + 1) := by
          rw [show (2 * (q : ℤ) * (n + 1)) = ((2 * q * (n + 1) : ℕ) : ℤ) by push_cast; ring]
          exact Int.toNat_natCast _
        rw [this, show (2 * (q : ℤ)).toNat = 2 * q by
          rw [show (2 * (q : ℤ)) = ((2 * q : ℕ) : ℤ) by push_cast; ring]; exact Int.toNat_natCast _]
        ring

end AlmostSpecG2
