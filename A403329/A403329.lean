/-!
# Minimum permanents of Hessenberg–Toeplitz matrices (OEIS A403329)

No Mathlib dependency. Indices start at zero. The permanent is defined
by expansion along column zero, for arbitrary square arrays.
-/
namespace A403329

abbrev Row := Nat → Nat
abbrev Matrix := Nat → Nat → Nat

def total (f : Row) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def minor (M : Matrix) (r : Nat) : Matrix :=
  fun i j => M (if i < r then i else i+1) (j+1)

def permanent : Nat → Matrix → Nat
  | 0, _ => 1
  | n+1, M => total (fun i => M i 0 * permanent n (minor M i)) (n+1)

/-- The top row starts at offset k. Below it the matrix is unchanged.
    At k = 0 this is the ordinary upper Hessenberg–Toeplitz matrix. -/
def ht (b : Nat) (t : Row) (k : Nat) : Matrix
  | 0, j => t (k+j)
  | i+1, j => if j < i then 0 else if j = i then b else t (j-(i+1))

def P (b : Nat) (t : Row) (n : Nat) := permanent n (ht b t 0)

theorem cut0 (b : Nat) (t : Row) (k : Nat) :
    minor (ht b t k) 0 = ht b t 0 := by
  funext i j
  cases i with
  | zero => simp [minor, ht]
  | succ i => simp [minor, ht]

theorem cut1 (b : Nat) (t : Row) (k : Nat) :
    minor (ht b t k) 1 = ht b t (k+1) := by
  funext i j
  cases i with
  | zero => simp [minor, ht, Nat.add_assoc, Nat.add_comm 1]
  | succ i => simp [minor, ht]

theorem two_terms (f : Row) (h : ∀ i, f (i+2) = 0) (n : Nat) :
    total f (n+2) = f 0 + f 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, h, Nat.add_zero]

theorem expand (b : Nat) (t : Row) (k n : Nat) :
    permanent (n+2) (ht b t k) =
      t k * P b t (n+1) + b * permanent (n+1) (ht b t (k+1)) := by
  rw [permanent, two_terms]
  · rw [cut0, cut1]
    simp [ht, P]
  · intro i
    simp [ht]

/-- The top-row expansion in nested form. -/
def E (b : Nat) (t p : Row) : Nat → Nat → Nat
  | 0, k => t k * p 0
  | n+1, k => t k * p (n+1) + b * E b t p n (k+1)

theorem row_expansion (b : Nat) (t : Row) (n k : Nat) :
    permanent (n+1) (ht b t k) = E b t (P b t) n k := by
  induction n generalizing k with
  | zero => simp [permanent, total, ht, E, P]
  | succ n ih => rw [expand, ih, E]

theorem step (b : Nat) (t : Row) (n : Nat) :
    P b t (n+1) = E b t (P b t) n 0 := row_expansion b t n 0

theorem base (b : Nat) (t : Row) : P b t 0 = 1 := rfl

theorem first (b : Nat) (t : Row) : P b t 1 = t 0 := by
  rw [step, E, base, Nat.mul_one]

/-- A weak hypothesis, also inherited by all shorter prefixes. -/
structure Distinct (b : Nat) (t : Row) (n : Nat) : Prop where
  pos : 1 ≤ b
  entry : ∀ i, i < n → 1 ≤ t i
  avoid : ∀ i, i < n → t i ≠ b
  inj : ∀ i j, i < j → j < n → t i ≠ t j

/-- The n+1 labels b,t(0),…,t(n-1) use 1,…,n+1 exactly once. -/
structure Valid (b : Nat) (t : Row) (n : Nat) : Prop extends Distinct b t n where
  bound : b ≤ n+1
  upper : ∀ i, i < n → t i ≤ n+1
  covers : ∀ x, 1 ≤ x → x ≤ n+1 → x = b ∨ ∃ i, i < n ∧ t i = x

theorem Distinct.shrink {b n m : Nat} {t : Row}
    (h : Distinct b t n) (hm : m ≤ n) : Distinct b t m :=
  ⟨h.pos, fun i hi => h.entry i (Nat.lt_of_lt_of_le hi hm),
   fun i hi => h.avoid i (Nat.lt_of_lt_of_le hi hm),
   fun i j hij hj => h.inj i j hij (Nat.lt_of_lt_of_le hj hm)⟩

def ascRow (i : Nat) := i+2
def C : Row := P 1 ascRow

theorem asc_valid (n : Nat) : Valid 1 ascRow n := by
  constructor
  · constructor
    · exact Nat.le_refl 1
    · intro i _; unfold ascRow; omega
    · intro i _; unfold ascRow; omega
    · intro i j hij _; unfold ascRow; omega
  · omega
  · intro i hi; unfold ascRow; omega
  · intro x hx hy
    by_cases e : x = 1
    · exact Or.inl e
    · right
      exact ⟨x-2, by omega, by unfold ascRow; omega⟩

theorem c_step (n : Nat) : C (n+1) = E 1 ascRow C n 0 := step 1 ascRow n

def S : Row
  | 0 => C 0
  | n+1 => C (n+1) + S n

theorem shift (n k : Nat) :
    E 1 ascRow C n (k+1) = E 1 ascRow C n k + S n := by
  induction n generalizing k with
  | zero =>
    simp only [E, S, ascRow]
    rw [show k+1+2 = (k+2)+1 by omega, Nat.add_mul (k+2) 1, Nat.one_mul]
  | succ n ih =>
    simp only [E, S, ascRow, Nat.one_mul]
    rw [ih (k+1), show k+1+2 = (k+2)+1 by omega, Nat.add_mul (k+2) 1, Nat.one_mul]
    omega

theorem c_sum (n : Nat) : C (n+2) = 3 * C (n+1) + S n := by
  rw [c_step (n+1), E, shift n 0, ← c_step n, Nat.one_mul]
  change 2 * C (n+1) + (C (n+1) + S n) = _
  omega

theorem c_rec (n : Nat) :
    C (n+3) + 2 * C (n+1) = 4 * C (n+2) := by
  have h := c_sum (n+1)
  rw [S] at h
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  have := c_sum n
  omega

theorem c_two : C 2 = 7 := by decide
theorem c_three : C 3 = 24 := by decide
theorem c_four : C 4 = 82 := by decide

/- Subdiagonal one. A first departure from 2,3,… pays for every
   remaining discrepancy, even if the later entries arrive out of order. -/

theorem gap (t : Row) (n k j : Nat)
    (h : ∀ i, k ≤ i → i ≤ k+n → k < t i + j) :
    E 1 ascRow C n k < E 1 t C n k + E 1 ascRow C n j := by
  induction n generalizing k j with
  | zero =>
    have u := h k (by omega) (by omega)
    simp only [E, ascRow, show C 0 = 1 from rfl, Nat.mul_one]
    omega
  | succ n ih =>
    have u := h k (by omega) (by omega)
    have v : ascRow k ≤ t k + ascRow j := by unfold ascRow; omega
    have w := Nat.mul_le_mul_right (C (n+1)) v
    rw [Nat.add_mul (t k)] at w
    have tail := ih (k+1) (j+1) (by
      intro i hi hn
      have := h i (by omega) (by omega)
      omega)
    simp only [E, Nat.one_mul]
    omega

theorem ordered (t : Row) (n k : Nat)
    (lo : ∀ i, k ≤ i → i ≤ k+n → k+2 ≤ t i)
    (diff : ∀ i j, k ≤ i → i < j → j ≤ k+n → t i ≠ t j) :
    E 1 ascRow C n k ≤ E 1 t C n k := by
  induction n generalizing k with
  | zero =>
    simp only [E]
    exact Nat.mul_le_mul_right _ (lo k (by omega) (by omega))
  | succ n ih =>
    have h := lo k (by omega) (by omega)
    simp only [E, Nat.one_mul]
    by_cases eq : t k = k+2
    · have tail := ih (k+1) (by
        intro i hi hn
        have hlo := lo i (by omega) (by omega)
        have := diff k i (by omega) (by omega) (by omega)
        omega) (by
        intro i j hi hij hj
        exact diff i j (by omega) hij (by omega))
      rw [show t k = ascRow k from eq]
      exact Nat.add_le_add (Nat.le_refl _) tail
    · have tail := gap t n (k+1) 0 (by
        intro i hi hn
        have := lo i (by omega) (by omega)
        omega)
      rw [← c_step n] at tail
      have v : ascRow k + 1 ≤ t k := by unfold ascRow; omega
      have w := Nat.mul_le_mul_right (C (n+1)) v
      rw [Nat.add_mul (ascRow k), Nat.one_mul] at w
      omega

/-- If the comparison is an equality then every label matches. -/
theorem ordered_eq (t : Row) (n k : Nat)
    (lo : ∀ i, k ≤ i → i ≤ k+n → k+2 ≤ t i)
    (diff : ∀ i j, k ≤ i → i < j → j ≤ k+n → t i ≠ t j)
    (same : E 1 t C n k ≤ E 1 ascRow C n k) :
    ∀ i, k ≤ i → i ≤ k+n → t i = i+2 := by
  induction n generalizing k with
  | zero =>
    intro i hi htop
    have h := lo k (by omega) (by omega)
    simp only [E, ascRow, show C 0 = 1 from rfl, Nat.mul_one] at same
    rw [show i = k by omega]
    omega
  | succ n ih =>
    have h := lo k (by omega) (by omega)
    simp only [E, Nat.one_mul] at same
    by_cases eq : t k = k+2
    · rw [show t k = ascRow k from eq] at same
      intro i hi htop
      by_cases w : i = k
      · subst i; exact eq
      · refine ih (k+1) ?_ ?_ ?_ i (by omega) (by omega)
        · intro j hj hn
          have hl := lo j (by omega) (by omega)
          have hd := diff k j (by omega) (by omega) (by omega)
          omega
        · intro j l hj hjl hl
          exact diff j l (by omega) hjl (by omega)
        · omega
    · have tail := gap t n (k+1) 0 (by
        intro i hi hn
        have := lo i (by omega) (by omega)
        omega)
      rw [← c_step n] at tail
      have v : ascRow k + 1 ≤ t k := by unfold ascRow; omega
      have w := Nat.mul_le_mul_right (C (n+1)) v
      rw [Nat.add_mul (ascRow k), Nat.one_mul] at w
      omega

theorem monoE (t p : Row) (n k : Nat) (h : ∀ i, i ≤ n → C i ≤ p i) :
    E 1 t C n k ≤ E 1 t p n k := by
  induction n generalizing k with
  | zero =>
    simp only [E]
    exact Nat.mul_le_mul_left _ (h 0 (by omega))
  | succ n ih =>
    simp only [E, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ (by omega)))
      (ih _ (fun i hi => h i (by omega)))

theorem unit_lower (t : Row) (n : Nat) (h : Distinct 1 t n) :
    C n ≤ P 1 t n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Nat.le_refl 1
    | succ n =>
      rw [c_step, step]
      refine Nat.le_trans (ordered t n 0 ?lo ?diff) ?rest
      case rest => exact monoE t (P 1 t) n 0 (fun i hi =>
          ih i (by omega) (h.shrink (by omega)))
      case lo =>
        intro i _ hi
        have := h.entry i (by omega)
        have := h.avoid i (by omega)
        omega
      case diff =>
        intro i j _ hij hj
        exact h.inj i j hij (by omega)

/- For b ≥ 2 it suffices to retain the first three terms.
   At size four we also retain a lower bound on the fourth term. -/

theorem at_two {b : Nat} {t : Row} (h : Distinct b t 2) (hb : 2 ≤ b) :
    7 ≤ P b t 2 := by
  have a := h.entry 0 (by decide)
  have d := h.entry 1 (by decide)
  have e := h.avoid 0 (by decide)
  have f := h.avoid 1 (by decide)
  have g := h.inj 0 1 (by decide) (by decide)
  rw [step, E, E, first, base, Nat.mul_one, Nat.zero_add]
  by_cases u : t 0 = 1
  · have v : 6 ≤ b * t 1 := by
      by_cases z : b = 2
      · exact Nat.mul_le_mul (show 2 ≤ b from hb) (show 3 ≤ t 1 by omega)
      · exact Nat.mul_le_mul (show 3 ≤ b by omega) (show 2 ≤ t 1 by omega)
    rw [u]
    omega
  · by_cases z : t 0 = 2
    · have v := Nat.mul_le_mul (show 3 ≤ b by omega) d
      rw [z]
      omega
    · have v := Nat.mul_le_mul (show 3 ≤ t 0 by omega) (show 3 ≤ t 0 by omega)
      omega

theorem weights {b : Nat} {t : Row} (h : Distinct b t 3) (hb : 2 ≤ b) :
    (t 0 = 1 ∧ 6 ≤ b * t 1 ∧ 12 ≤ b * b * t 2) ∨
    (t 0 = 2 ∧ 3 ≤ b * t 1 ∧ 9 ≤ b * b * t 2) ∨
    (3 ≤ t 0 ∧ 2 ≤ b * t 1 ∧ 4 ≤ b * b * t 2) := by
  have a := h.entry 0 (by decide)
  have d := h.entry 1 (by decide)
  have e := h.entry 2 (by decide)
  have f := h.avoid 0 (by decide)
  have g := h.avoid 1 (by decide)
  have j := h.avoid 2 (by decide)
  have u := h.inj 0 1 (by decide) (by decide)
  have v := h.inj 0 2 (by decide) (by decide)
  by_cases w : t 0 = 1
  · left
    refine ⟨w, ?_, ?_⟩
    · by_cases z : b = 2
      · exact Nat.mul_le_mul hb (show 3 ≤ t 1 by omega)
      · exact Nat.mul_le_mul (show 3 ≤ b by omega) (show 2 ≤ t 1 by omega)
    · by_cases z : b = 2
      · exact Nat.mul_le_mul (Nat.mul_le_mul hb hb) (show 3 ≤ t 2 by omega)
      · exact Nat.mul_le_mul (Nat.mul_le_mul hb (show 3 ≤ b by omega))
          (show 2 ≤ t 2 by omega)
  · by_cases z : t 0 = 2
    · have v3 : 3 ≤ b := by omega
      exact Or.inr (Or.inl ⟨z, Nat.mul_le_mul v3 d, Nat.mul_le_mul (Nat.mul_le_mul v3 v3) e⟩)
    · exact Or.inr (Or.inr ⟨by omega, Nat.mul_le_mul hb d,
        Nat.mul_le_mul (Nat.mul_le_mul hb hb) e⟩)

theorem head_bound (b : Nat) (t p : Row) (n k : Nat) :
    t k * p n ≤ E b t p n k := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [E]; exact Nat.le_add_right _ _

theorem triple {b : Nat} {t : Row} (h : Distinct b t 3) (hb : 2 ≤ b)
    (n e : Nat) (extra : t 2 * P b t n + e ≤ E b t (P b t) n 2) :
    (P b t (n+2) + 6 * P b t (n+1) + 12 * P b t n + 4*e ≤ P b t (n+3)) ∨
    (2 * P b t (n+2) + 3 * P b t (n+1) + 9 * P b t n + 4*e ≤ P b t (n+3)) ∨
    (3 * P b t (n+2) + 2 * P b t (n+1) + 4 * P b t n + 4*e ≤ P b t (n+3)) := by
  have eq : P b t (n+3) = t 0 * P b t (n+2) + b * t 1 * P b t (n+1)
      + b * b * E b t (P b t) n 2 := by
    rw [step b t (n+2), E, E, Nat.mul_add b, ← Nat.mul_assoc, ← Nat.mul_assoc b b,
      ← Nat.add_assoc (t 0 * P b t (n+2))]
  have w := Nat.mul_le_mul_left (b*b) extra
  rw [Nat.mul_add (b*b), ← Nat.mul_assoc (b*b)] at w
  have z := Nat.mul_le_mul_right e (Nat.mul_le_mul hb hb)
  rcases weights h hb with ⟨u,v,r⟩ | ⟨u,v,r⟩ | ⟨u,v,r⟩
  · left
    rw [u, Nat.one_mul] at eq
    have s := Nat.mul_le_mul_right (P b t (n+1)) v
    have q := Nat.mul_le_mul_right (P b t n) r
    omega
  · right; left
    rw [u] at eq
    have s := Nat.mul_le_mul_right (P b t (n+1)) v
    have q := Nat.mul_le_mul_right (P b t n) r
    omega
  · right; right
    have a := Nat.mul_le_mul_right (P b t (n+2)) u
    have s := Nat.mul_le_mul_right (P b t (n+1)) v
    have q := Nat.mul_le_mul_right (P b t n) r
    omega

theorem at_three {b : Nat} {t : Row} (h : Distinct b t 3) (hb : 2 ≤ b) :
    25 ≤ P b t 3 := by
  have x : 1 ≤ P b t 1 := by rw [first]; exact h.entry 0 (by decide)
  have y := at_two (h.shrink (by decide)) hb
  have z := base b t
  have cases3 := triple h hb 0 0 (head_bound b t (P b t) 0 2)
  simp only [Nat.zero_add] at cases3
  omega

theorem at_four {b : Nat} {t : Row} (h : Distinct b t 4) (hb : 2 ≤ b) :
    83 ≤ P b t 4 := by
  have x : 1 ≤ P b t 1 := by rw [first]; exact h.entry 0 (by decide)
  have y := at_two (h.shrink (by decide)) hb
  have z := at_three (h.shrink (by decide)) hb
  have extra : t 2 * P b t 1 + 1 ≤ E b t (P b t) 1 2 := by
    rw [E, E, base, Nat.mul_one]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul h.pos (h.entry 3 (by decide)))
  have cases4 := triple (h.shrink (by decide)) hb 1 1 extra
  simp only [Nat.reduceAdd] at cases4
  omega

theorem c_pos (n : Nat) : 1 ≤ C (n+2) := by
  induction n with
  | zero => rw [c_two]; decide
  | succ n ih =>
    have q := c_sum (n+1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at q ⊢
    omega

theorem nonunit_lower {b : Nat} {t : Row} (hb : 2 ≤ b) (n : Nat)
    (h : Distinct b t (n+2)) : C (n+2) + (if n = 0 then 0 else 1) ≤ P b t (n+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [c_two]; exact at_two h hb
    | 1 => rw [c_three]; exact at_three h hb
    | 2 => rw [c_four]; exact at_four h hb
    | m+3 =>
      have x := ih m (by omega) (h.shrink (by omega))
      have y := ih (m+1) (by omega) (h.shrink (by omega))
      have z := ih (m+2) (by omega) (h.shrink (by omega))
      rw [if_neg (by omega : m+3 ≠ 0)]
      have pos := c_pos m
      have a := c_rec m
      have d := c_rec (m+1)
      have f := c_rec (m+2)
      have bound := triple (h.shrink (by omega)) hb (m+2) 0
        (head_bound b t (P b t) (m+2) 2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at y z d f bound ⊢
      omega

/-- The sorted witness is optimal even if the labels need only be
    distinct positive integers, with no upper bound. -/
theorem extremal (n b : Nat) (t : Row) (h : Distinct b t (n+2)) :
    C (n+2) ≤ P b t (n+2) := by
  by_cases e : b = 1
  · subst b
    exact unit_lower t (n+2) h
  · have := h.pos
    exact Nat.le_trans (Nat.le_add_right _ _) (nonunit_lower (by omega) n h)

/-- From order three onward all the displayed labels are forced. -/
theorem rigidity (n b : Nat) (t : Row) (h : Distinct b t (n+3))
    (eq : P b t (n+3) = C (n+3)) :
    b = 1 ∧ ∀ i, i < n+3 → t i = i+2 := by
  by_cases e : b = 1
  · subst b
    refine ⟨rfl, ?_⟩
    have lower := monoE t (P 1 t) (n+2) 0
      (fun i hi => unit_lower t i (h.shrink (by omega)))
    rw [← step, eq, c_step (n+2)] at lower
    intro i hi
    refine ordered_eq t (n+2) 0 ?_ ?_ lower i (by omega) (by omega)
    · intro j _ hj
      have u := h.entry j (by omega)
      have v := h.avoid j (by omega)
      omega
    · intro j l _ hjl hl
      exact h.inj j l hjl (by omega)
  · have u := h.pos
    have v := nonunit_lower (by omega) (n+1) h
    rw [if_neg (by omega : n+1 ≠ 0)] at v
    simp only [Nat.add_assoc, Nat.reduceAdd] at v
    omega

/-- A direct minimum specification, with attainment and universal bound. -/
def IsMinimum (n v : Nat) : Prop :=
  (∃ b t, Valid b t n ∧ P b t n = v) ∧
  (∀ b t, Valid b t n → v ≤ P b t n)

theorem optimum (n : Nat) : IsMinimum (n+2) (C (n+2)) :=
  ⟨⟨1, ascRow, asc_valid (n+2), rfl⟩,
   fun b t h => extremal n b t h.toDistinct⟩

theorem unique_min {n x y : Nat} (hx : IsMinimum n x) (hy : IsMinimum n y) :
    x = y := by
  obtain ⟨b, t, h, eq⟩ := hx.1
  obtain ⟨d, s, g, es⟩ := hy.1
  have u := hx.2 d s g
  have v := hy.2 b t h
  rw [es] at u
  rw [eq] at v
  exact Nat.le_antisymm u v

/-- The sequence including the two exceptional small sizes. -/
def a : Row
  | 0 => 1
  | 1 => 1
  | n+2 => C (n+2)

theorem is_minimum (n : Nat) : IsMinimum n (a n) := by
  match n with
  | 0 =>
    exact ⟨⟨1, ascRow, asc_valid 0, rfl⟩, fun _ _ _ => Nat.le_refl 1⟩
  | 1 =>
    have hv : Valid 2 (fun _ => 1) 1 := by
      constructor
      · constructor
        · decide
        · intro _ _; exact Nat.le_refl 1
        · intro _ _; decide
        · intro i j hij hj; omega
      · decide
      · intro _ _; decide
      · intro x hx hy
        by_cases w : x = 2
        · exact Or.inl w
        · exact Or.inr ⟨0, by decide, by omega⟩
    refine ⟨⟨2, (fun _ => 1), hv, first 2 (fun _ => 1)⟩, ?_⟩
    intro b t h
    rw [first]
    exact h.entry 0 (by decide)
  | m+2 => exact optimum m

/-- Sik's conjecture, with the order written as n+4 and no subtraction. -/
theorem recurrence (n : Nat) :
    a (n+4) + 2 * a (n+2) = 4 * a (n+3) :=
  c_rec (n+1)

/-- The recurrence directly in terms of the three optimization problems. -/
theorem conjecture (n x y z : Nat)
    (hx : IsMinimum (n+2) x) (hy : IsMinimum (n+3) y)
    (hz : IsMinimum (n+4) z) : z = 4*y - 2*x := by
  rw [unique_min hx (is_minimum _), unique_min hy (is_minimum _),
    unique_min hz (is_minimum _)]
  have := recurrence n
  omega

end A403329

#print axioms A403329.is_minimum
#print axioms A403329.rigidity
#print axioms A403329.conjecture
