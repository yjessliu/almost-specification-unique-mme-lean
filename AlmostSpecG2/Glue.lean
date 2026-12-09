import AlmostSpecG2.Separated
import AlmostSpecG2.Entropy

/-! # Theorem E, gluing part: framed blocks glued by almost specification, injectivity of the
glued words, and the weighted count. -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A glued pair `(g, ȳ)` produced for the input block `y`: a gap word of length `τ` carrying
three disjoint copies of the marker `o`, followed by a copy `ȳ` of `y` with at most two changes,
at most one of them after the initial `β`. -/
def Good (o β : List α) (τ : ℕ) (y : List α) (p : List α × List α) : Prop :=
  p.1.length = τ ∧ HasCopies o 3 p.1 ∧ p.2.length = y.length ∧ ham y p.2 ≤ 2 ∧
    ham (y.drop β.length) (p.2.drop β.length) ≤ 1

/-- The glued word `g₁ ȳ₁ g₂ ȳ₂ ⋯`. -/
def flat (out : List (List α × List α)) : List α := (out.map (fun p => p.1 ++ p.2)).flatten

lemma ham_take_drop {u v : List α} (h : u.length = v.length) (k : ℕ) :
    ham u v = ham (u.take k) (v.take k) + ham (u.drop k) (v.drop k) := by
  conv_lhs => rw [← List.take_append_drop k u, ← List.take_append_drop k v]
  exact ham_append _ _ (by simp [h])

lemma forall₂_and {R : List α → List α → Prop} {Q₁ : List α → Prop}
    {β' : Type*} {R' : List α → β' → Prop} {Q₂ : β' → Prop} :
    ∀ {l₁ : List (List α)} {l₂ : List β'}, List.Forall₂ R' l₁ l₂ → (∀ a ∈ l₁, Q₁ a) →
      (∀ b ∈ l₂, Q₂ b) → List.Forall₂ (fun a b => R' a b ∧ Q₁ a ∧ Q₂ b) l₁ l₂
  | _, _, List.Forall₂.nil, _, _ => List.Forall₂.nil
  | _, _, List.Forall₂.cons h t, h1, h2 =>
    List.Forall₂.cons ⟨h, h1 _ (by simp), h2 _ (by simp)⟩
      (forall₂_and (R := R) t (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
        (fun b hb => h2 b (List.mem_cons_of_mem _ hb)))

lemma split_pairs (R : List α → List α → Prop) (c : List α) (B : List α → List α) :
    ∀ (ys ws' : List (List α)), List.Forall₂ R ((ys.map (fun y => [c, B y])).flatten) ws' →
      ∃ out : List (List α × List α), List.Forall₂ (fun y p => R c p.1 ∧ R (B y) p.2) ys out ∧
        ws'.flatten = flat out
  | [], ws', h => by
    simp only [List.map_nil, List.flatten_nil, List.forall₂_nil_left_iff] at h
    subst h; exact ⟨[], List.Forall₂.nil, by simp [flat]⟩
  | y :: ys, ws', h => by
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at h
    rw [List.forall₂_cons_left_iff] at h
    obtain ⟨c1, r1, h1, h, rfl⟩ := h
    rw [List.forall₂_cons_left_iff] at h
    obtain ⟨b1, r2, h2, h, rfl⟩ := h
    obtain ⟨out, hout, hfl⟩ := split_pairs R c B ys _ h
    exact ⟨(c1, b1) :: out, List.Forall₂.cons ⟨h1, h2⟩ hout,
      by simp [flat, hfl, List.append_assoc]⟩

/-- One glued pair is good. -/
lemma good_of_pair {L : Set (List α)} {o c β : List α} (hco : HasCopies o 5 c) {e : ℕ}
    {Py y c' B' : List α} (hPlen : Py.length = e)
    (hc'len : c'.length = c.length) (hc'h : ham c c' ≤ 2)
    (hB'len : B'.length = (Py ++ y).length) (hB'h : ham (Py ++ y) B' ≤ 2)
    (hforce : 1 ≤ ham ((Py ++ y).take (e + β.length)) (B'.take (e + β.length))) :
    Good o β (c.length + e) y (c' ++ B'.take e, B'.drop e) := by
  have hBl : B'.length = e + y.length := by simp [hB'len, hPlen]
  have h1 := ham_take_drop hB'len.symm e
  have htk : (Py ++ y).take e = Py := by rw [← hPlen]; simp
  have hdr : (Py ++ y).drop e = y := by rw [← hPlen]; simp
  rw [htk, hdr] at h1
  have h2 := ham_take_drop hB'len.symm (e + β.length)
  have hdr2 : (Py ++ y).drop (e + β.length) = y.drop β.length := by
    rw [← hPlen, List.drop_append]; simp
  have hdr3 : B'.drop (e + β.length) = (B'.drop e).drop β.length := by
    rw [List.drop_drop]
  rw [hdr2, hdr3] at h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, hc'len]; omega
  · exact (copies_survive 5 3 2 c c' rfl hco hc'len hc'h).append _
  · simp only [List.length_drop]; omega
  · show ham y (B'.drop e) ≤ 2; omega
  · show ham (y.drop β.length) ((B'.drop e).drop β.length) ≤ 1; omega

/-- **Gluing.** Spacers `c` (with five copies of `o`) and blocks `P(y) y` glued by almost
specification with two mistakes per word; a forcing hypothesis puts one change of each block into
its first `e + |β|` letters. -/
theorem glue_generic {L Y : Set (List α)} (hL : Factorial L) (hAS : AlmostSpec (fun _ => 2) L)
    {o c β : List α} (hc : c ∈ L) (hco : HasCopies o 5 c) {e : ℕ} (P : List α → List α)
    (hPlen : ∀ y, (P y).length = e)
    (hB : ∀ y ∈ Y, β <+: y → P y ++ y ∈ L)
    (hforce : ∀ y ∈ Y, β <+: y → ∀ c' B' : List α, c'.length = c.length → ham c c' ≤ 2 →
      B'.length = (P y ++ y).length → c' ++ B' ∈ L →
      1 ≤ ham ((P y ++ y).take (e + β.length)) (B'.take (e + β.length))) :
    ∀ ys : List (List α), (∀ y ∈ ys, y ∈ Y ∧ β <+: y) →
      ∃ out, List.Forall₂ (Good o β (c.length + e)) ys out ∧ flat out ∈ L := by
  intro ys hys
  have hmem : ∀ w ∈ (ys.map (fun y => [c, P y ++ y])).flatten, w ∈ L := by
    intro w hw
    simp only [List.mem_flatten, List.mem_map] at hw
    obtain ⟨_, ⟨y, hy, rfl⟩, hw⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hc
    · exact hB y (hys y hy).1 (hys y hy).2
  obtain ⟨ws', hF, hfl⟩ := hAS _ hmem
  obtain ⟨out, hout, hws⟩ := split_pairs _ c (fun y => P y ++ y) ys ws' hF
  rw [hws] at hfl
  have hinf : ∀ p ∈ out, p.1 ++ p.2 ∈ L := fun p hp =>
    hL _ _ hfl (List.infix_of_mem_flatten (List.mem_map_of_mem hp))
  have hall := forall₂_and (R := fun _ _ => True) hout (fun y hy => hys y hy) hinf
  refine ⟨out.map (fun p => (p.1 ++ p.2.take e, p.2.drop e)), ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    refine hall.imp ?_
    rintro y ⟨c', B'⟩ ⟨⟨⟨-, hc'len, hc'h⟩, ⟨-, hB'len, hB'h⟩⟩, ⟨hy, hβ⟩, hcB⟩
    exact good_of_pair (L := L) hco (hPlen y) hc'len hc'h hB'len hB'h
      (hforce y hy hβ c' B' hc'len hc'h hB'len hcB)
  · have : flat (out.map (fun p => (p.1 ++ p.2.take e, p.2.drop e))) = flat out := by
      simp only [flat, List.map_map]
      congr 1; apply List.map_congr_left; intro p _
      simp [List.append_assoc]
    rw [this]; exact hfl

end AlmostSpecG2
