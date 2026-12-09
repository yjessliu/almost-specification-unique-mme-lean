import AlmostSpecG2.Statement

/-! # Basic facts about words, Hamming distance, factorial sets -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

variable {α : Type*} [DecidableEq α]

@[simp] lemma ham_nil_left (v : List α) : ham [] v = 0 := by simp [ham]
@[simp] lemma ham_nil_right (u : List α) : ham u [] = 0 := by simp [ham]

lemma ham_cons (a b : α) (u v : List α) :
    ham (a :: u) (b :: v) = (if a = b then 0 else 1) + ham u v := by
  simp only [ham, List.zip_cons_cons, List.countP_cons]
  split_ifs with h <;> simp_all [Nat.add_comm]

@[simp] lemma ham_self (u : List α) : ham u u = 0 := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ham_cons, ih]

lemma ham_comm (u v : List α) : ham u v = ham v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v => simp [ham_cons, ih, eq_comm]

lemma ham_append {u₁ v₁ : List α} (u₂ v₂ : List α) (h : u₁.length = v₁.length) :
    ham (u₁ ++ u₂) (v₁ ++ v₂) = ham u₁ v₁ + ham u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v₁ with
    | nil => simp at h
    | cons b v =>
      simp only [List.cons_append, ham_cons]
      rw [ih (by simpa using h)]; ring

lemma ham_eq_zero {u v : List α} (h : u.length = v.length) (h0 : ham u v = 0) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      rw [ham_cons] at h0
      have h1 : a = b := by by_contra hab; simp [hab] at h0
      subst h1
      simp at h0
      rw [ih (by simpa using h) h0]

lemma ham_triangle {u v w : List α} (h1 : u.length = v.length) (h2 : v.length = w.length) :
    ham u w ≤ ham u v + ham v w := by
  induction u generalizing v w with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp at h1
    | cons b v =>
      cases w with
      | nil => simp at h2
      | cons c w =>
        simp only [ham_cons]
        have := ih (v := v) (w := w) (by simpa using h1) (by simpa using h2)
        split_ifs <;> first | omega | (exfalso; simp_all)

lemma ham_le_length (u v : List α) : ham u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [ham_cons]; have := ih v; simp only [List.length_cons]; split_ifs <;> omega

lemma ham_pos_of_ne {u v : List α} (h : u.length = v.length) (hne : u ≠ v) : 1 ≤ ham u v := by
  by_contra h0; exact hne (ham_eq_zero h (by omega))

/-- Splitting a word of the same length as `u₁ ++ u₂`. -/
lemma exists_split_of_length {u₁ u₂ w : List α} (h : w.length = u₁.length + u₂.length) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₁.length = u₁.length ∧ w₂.length = u₂.length :=
  ⟨w.take u₁.length, w.drop u₁.length, by simp, by simp; omega, by simp; omega⟩

/-! ### Factorial sets -/

lemma Factorial.mem_of_infix {L : Set (List α)} (hL : Factorial L) {u w : List α}
    (hw : w ∈ L) (h : u <:+: w) : u ∈ L := hL u w hw h

lemma Factorial.left {L : Set (List α)} (hL : Factorial L) {u v : List α} (h : u ++ v ∈ L) :
    u ∈ L := hL _ _ h (List.infix_append' [] u v |>.trans (by simp))

lemma Factorial.right {L : Set (List α)} (hL : Factorial L) {u v : List α} (h : u ++ v ∈ L) :
    v ∈ L := hL _ _ h (List.infix_append u v [] |>.trans (by simp))

lemma Factorial.mid {L : Set (List α)} (hL : Factorial L) {u v w : List α}
    (h : u ++ v ++ w ∈ L) : v ∈ L := hL _ _ h (List.infix_append u v w)

lemma Factorial.nil_mem {L : Set (List α)} (hL : Factorial L) {w : List α} (h : w ∈ L) :
    [] ∈ L := hL _ _ h List.nil_infix

lemma IsLang.factorial {L : Set (List α)} (hL : IsLang L) : Factorial L := hL.1

/-! ### Disjoint occurrences -/

/-- `w` contains `k` pairwise disjoint occurrences of `o` (left to right). -/
def HasCopies (o : List α) : ℕ → List α → Prop
  | 0, _ => True
  | k + 1, w => ∃ a b, w = a ++ o ++ b ∧ HasCopies o k b

lemma HasCopies.prepend {o : List α} {k : ℕ} {w : List α} (h : HasCopies o k w) (p : List α) :
    HasCopies o k (p ++ w) := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨a, b, rfl, hb⟩ := h
    exact ⟨p ++ a, b, by simp, hb⟩

lemma HasCopies.append {o : List α} {k : ℕ} {w : List α} (h : HasCopies o k w) (s : List α) :
    HasCopies o k (w ++ s) := by
  induction k generalizing w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a, b, rfl, hb⟩ := h
    exact ⟨a, b ++ s, by simp, ih hb⟩

lemma HasCopies.mono {o : List α} {k j : ℕ} {w : List α} (h : HasCopies o k w) (hjk : j ≤ k) :
    HasCopies o j w := by
  induction k generalizing w j with
  | zero => have : j = 0 := by omega
            subst this; trivial
  | succ k ih =>
    cases j with
    | zero => trivial
    | succ j =>
      obtain ⟨a, b, rfl, hb⟩ := h
      exact ⟨a, b, rfl, ih hb (by omega)⟩

/-- A word within Hamming distance `r` of a word of a factorial set avoiding `o` has at most `r`
disjoint occurrences of `o`. -/
lemma copies_le_ham {Y : Set (List α)} (hY : Factorial Y) {o : List α} (ho : o ∉ Y) :
    ∀ (k : ℕ) (w w' : List α), w ∈ Y → w'.length = w.length → HasCopies o k w' →
      k ≤ ham w w' := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro w w' hw hlen hc
    obtain ⟨a, b, rfl, hb⟩ := hc
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := exists_split_of_length (u₁ := a ++ o) (u₂ := b) (w := w)
      (by simp at hlen ⊢; omega)
    obtain ⟨x, y, rfl, hx, hy⟩ := exists_split_of_length (u₁ := a) (u₂ := o) (w := w₁)
      (by simpa using h1)
    have hw2 : w₂ ∈ Y := hY.right hw
    have hy' : y ≠ o := fun h => ho (h ▸ hY.mid (u := x) (w := w₂) (by simpa using hw))
    have hpos : 1 ≤ ham y o := ham_pos_of_ne hy hy'
    have := ih w₂ b hw2 h2.symm hb
    rw [ham_append _ _ (by simp [hx, hy]), ham_append _ _ hx]
    omega

/-- Changing at most `r` letters of a word with `k + r` disjoint copies of `o` leaves `k`
disjoint copies. -/
lemma copies_survive {o : List α} :
    ∀ (n k r : ℕ) (w w' : List α), k + r = n → HasCopies o n w → w'.length = w.length →
      ham w w' ≤ r → HasCopies o k w' := by
  intro n
  induction n with
  | zero => intro k r w w' hn _ _ _; have : k = 0 := by omega
            subst this; trivial
  | succ n ih =>
    intro k r w w' hn hc hlen hham
    obtain ⟨a, b, rfl, hb⟩ := hc
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := exists_split_of_length (u₁ := a ++ o) (u₂ := b) (w := w')
      (by simp at hlen ⊢; omega)
    obtain ⟨x, y, rfl, hx, hy⟩ := exists_split_of_length (u₁ := a) (u₂ := o) (w := w₁)
      (by simpa using h1)
    rw [ham_append _ _ (by simp [hx, hy]), ham_append _ _ hx.symm] at hham
    by_cases hyo : y = o
    · subst hyo
      cases k with
      | zero => trivial
      | succ k => exact ⟨x, w₂, by simp, ih k r b w₂ (by omega) hb h2 (by omega)⟩
    · have hpos : 1 ≤ ham o y := ham_pos_of_ne hy.symm (Ne.symm hyo)
      have := ih k (r - 1) b w₂ (by omega) hb h2 (by omega)
      simpa [List.append_assoc] using this.prepend (x ++ y)

/-! ### Words of a given length -/

section Len
variable [Fintype α]

/-- All words of length `n`. -/
def wordsOfLen (n : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin n → α)).image List.ofFn

@[simp] lemma mem_wordsOfLen {n : ℕ} {w : List α} : w ∈ wordsOfLen n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst h
    exact Finset.mem_image.mpr ⟨fun i => w.get i, Finset.mem_univ _, List.ofFn_get w⟩

lemma card_wordsOfLen (n : ℕ) : (wordsOfLen (α := α) n).card ≤ Fintype.card α ^ n := by
  unfold wordsOfLen
  refine (Finset.card_image_le).trans ?_
  simp

lemma level_subset (L : Set (List α)) (n : ℕ) : level L n ⊆ ↑(wordsOfLen (α := α) n) := by
  intro w hw; simpa using hw.2

lemma level_finite (L : Set (List α)) (n : ℕ) : (level L n).Finite :=
  (Finset.finite_toSet _).subset (level_subset L n)

lemma count_le_pow (L : Set (List α)) (n : ℕ) : count L n ≤ Fintype.card α ^ n := by
  unfold count
  calc (level L n).ncard ≤ (↑(wordsOfLen (α := α) n) : Set (List α)).ncard :=
        Set.ncard_le_ncard (level_subset L n) (Finset.finite_toSet _)
    _ = (wordsOfLen (α := α) n).card := Set.ncard_coe_finset _
    _ ≤ _ := card_wordsOfLen n

lemma count_mono {L L' : Set (List α)} (h : L' ⊆ L) (n : ℕ) : count L' n ≤ count L n :=
  Set.ncard_le_ncard (fun w hw => ⟨h hw.1, hw.2⟩) (level_finite L n)

lemma count_pos {L : Set (List α)} {n : ℕ} {w : List α} (hw : w ∈ L) (hn : w.length = n) :
    0 < count L n :=
  (Set.ncard_pos (level_finite L n)).mpr ⟨w, hw, hn⟩

/-- Submultiplicativity of word counts of a factorial set. -/
lemma count_add_le {D : Set (List α)} (hD : Factorial D) (a b : ℕ) :
    count D (a + b) ≤ count D a * count D b := by
  unfold count
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.take a, w.drop a)) ?_ ?_
    ((level_finite D a).prod (level_finite D b))
  · intro w hw
    refine ⟨⟨hD _ _ hw.1 (List.take_prefix a w).isInfix, by simp [hw.2]⟩,
      ⟨hD _ _ hw.1 (List.drop_suffix a w).isInfix, by simp [hw.2]⟩⟩
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    rw [← List.take_append_drop a w, ← List.take_append_drop a w', h.1, h.2]

lemma count_zero_of_nil {L : Set (List α)} (h : [] ∈ L) : count L 0 = 1 := by
  unfold count
  rw [Set.ncard_eq_one]
  refine ⟨[], ?_⟩
  ext w; simp only [level, Set.mem_setOf_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨h, rfl⟩

open Classical in
lemma count_eq_card (L : Set (List α)) (n : ℕ) :
    count L n = ((wordsOfLen n).filter (· ∈ L)).card := by
  unfold count
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [level, and_comm]

end Len

end AlmostSpecG2
