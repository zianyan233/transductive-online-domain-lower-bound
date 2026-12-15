import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace DomainTradeoff

/-- Existence of a shattered complete binary tree of depth `d`.
The two subtrees may use different points, exactly as in Littlestone shattering. -/
def Shatters {n : ℕ} (H : Finset (Fin n → Bool)) : ℕ → Prop
  | 0 => H.Nonempty
  | d + 1 => ∃ x : Fin n, Shatters (H.filter (fun h => h x = false)) d ∧
      Shatters (H.filter (fun h => h x = true)) d

theorem pow_le_card_of_shatters {n d : ℕ} {H : Finset (Fin n → Bool)}
    (h : Shatters H d) : 2 ^ d ≤ H.card := by
  classical
  induction d generalizing H with
  | zero => simpa [Shatters, Finset.card_pos] using h
  | succ d ih =>
    obtain ⟨x, h0, h1⟩ := h
    have hd : Disjoint (H.filter fun f => f x = false) (H.filter fun f => f x = true) := by
      simp only [Finset.disjoint_left, Finset.mem_filter]
      intro f hf hg
      simp [hf.2] at hg
    have hu : (H.filter fun f => f x = false) ∪ (H.filter fun f => f x = true) = H := by
      ext f
      cases hv : f x <;> simp [hv]
    have hc := Finset.card_union_of_disjoint hd
    rw [hu] at hc
    rw [pow_succ]
    have := ih h0
    have := ih h1
    omega

/-- The sequence `0, …, n-1` is public in advance. At round `i` only the
labels with indices strictly below `i` are passed to the learner. -/
abbrev Strategy (n : ℕ) := (i : Fin n) → (Fin i.val → Bool) → Bool

def predict {n : ℕ} (A : Strategy n) (f : Fin n → Bool) (i : Fin n) : Bool :=
  A i (fun j => f ⟨j.val, j.isLt.trans i.isLt⟩)

def mistakes {n : ℕ} (A : Strategy n) (f : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => predict A f i ≠ f i)

theorem mistakes_injective {n : ℕ} (A : Strategy n) : Function.Injective (mistakes A) := by
  intro f g he
  have hp (k : ℕ) : ∀ i : Fin n, i.val = k → f i = g i := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have hpast :
          (fun j : Fin i.val => f ⟨j.val, j.isLt.trans i.isLt⟩) =
          (fun j : Fin i.val => g ⟨j.val, j.isLt.trans i.isLt⟩) := by
        funext j
        exact ih j.val (hi ▸ j.isLt) ⟨j.val, j.isLt.trans i.isLt⟩ rfl
      have hpred : predict A f i = predict A g i := congrArg (A i) hpast
      have hm : (predict A f i ≠ f i) ↔ (predict A g i ≠ g i) := by
        simpa [mistakes] using (show i ∈ mistakes A f ↔ i ∈ mistakes A g by rw [he])
      rw [← hpred] at hm
      cases hh : predict A f i <;> cases hf : f i <;> cases hg : g i <;>
        simp_all
  funext i
  exact hp _ i rfl

/-- Exact Hamming-ball counting inequality for any deterministic learner
on the announced enumeration of the domain. -/
theorem binomial_bound {n d m : ℕ} {H : Finset (Fin n → Bool)}
    (hs : Shatters H d) (A : Strategy n)
    (hm : ∀ f ∈ H, (mistakes A f).card ≤ m) :
    2 ^ d ≤ ∑ j ∈ range (m + 1), n.choose j := by
  classical
  let families (j : ℕ) := (univ : Finset (Fin n)).powersetCard j
  have hsub : H.image (mistakes A) ⊆ (range (m + 1)).biUnion families := by
    intro s h
    obtain ⟨f, hH, rfl⟩ := mem_image.mp h
    apply mem_biUnion.mpr
    exact ⟨_, mem_range.mpr (Nat.lt_succ_of_le (hm f hH)),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc
    2 ^ d ≤ H.card := pow_le_card_of_shatters hs
    _ = (H.image (mistakes A)).card :=
      (card_image_of_injective _ (mistakes_injective A)).symm
    _ ≤ ((range (m + 1)).biUnion families).card := card_le_card hsub
    _ ≤ ∑ j ∈ range (m + 1), (families j).card := card_biUnion_le
    _ = _ := by simp [families, card_powersetCard]

private def ball (n m : ℕ) : ℕ :=
  ∑ j ∈ range (m + 1), n.choose j

private theorem ball_step (n m : ℕ) :
    ball (n + 1) (m + 1) = ball n (m + 1) + ball n m := by
  unfold ball
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (Nat.choose n) (m + 1)]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Finset.sum_add_distrib]
  omega

private theorem ball_le_pow (n m : ℕ) : ball n m ≤ (n + 1) ^ m := by
  induction n generalizing m with
  | zero =>
    simp only [ball, zero_add, one_pow]
    rw [Finset.sum_range_succ']
    simp
  | succ n ih =>
    cases m with
    | zero => simp [ball]
    | succ m =>
      rw [ball_step]
      calc
        ball n (m + 1) + ball n m ≤ (n + 1) ^ (m + 1) + (n + 1) ^ m :=
          Nat.add_le_add (ih _) (ih _)
        _ = (n + 1) ^ m * (n + 1 + 1) := by rw [pow_succ]; ring
        _ ≤ (n + 1 + 1) ^ (m + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem power_bound {n d m : ℕ} {H : Finset (Fin n → Bool)}
    (hs : Shatters H d) (A : Strategy n)
    (hm : ∀ f ∈ H, (mistakes A f).card ≤ m) :
    2 ^ d ≤ (n + 1) ^ m :=
  (binomial_bound hs A hm).trans (ball_le_pow n m)

private theorem square_le_pow_two (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2 : ℕ) t]
    have hstep : (t + 1) ^ 2 ≤ t ^ 2 * 2 := by
      nlinarith [show 3 * t ≤ t * t from Nat.mul_le_mul_right t (by omega)]
    exact hstep.trans (Nat.mul_le_mul_right 2 ih)

private theorem one_add_le_two_pow (a : ℕ) : a + 1 ≤ (2 : ℕ) ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

/-- On the unbounded subsequence `d = (2^t)^2`, no class of domain size
at most `a*d^k` admits a guarantee of `b*sqrt(d)`, for all sufficiently
large `t`. Natural constants suffice for every polynomial and big-O bound. -/
theorem polynomial_obstruction (a k b : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      ∀ n : ℕ, n ≤ a * ((2 ^ t) ^ 2) ^ k →
      ∀ H : Finset (Fin n → Bool), Shatters H ((2 ^ t) ^ 2) →
      ∀ A : Strategy n, ∃ f ∈ H, b * 2 ^ t < (mistakes A f).card := by
  classical
  refine ⟨(a + 2 * k) * b + 4, ?_⟩
  intro t ht n hn H hs A
  by_contra! hall
  have ht1 : 1 ≤ t := by omega
  have ht4 : 4 ≤ t := by omega
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  have hdom : n + 1 ≤ 2 ^ (a + 2 * t * k) := by
    calc
      n + 1 ≤ (a + 1) * ((2 ^ t) ^ 2) ^ k := by
        have hp : 0 < (((2 : ℕ) ^ t) ^ 2) ^ k := by positivity
        rw [add_mul, one_mul]
        omega
      _ ≤ (2 : ℕ) ^ a * ((2 ^ t) ^ 2) ^ k :=
        Nat.mul_le_mul_right _ (one_add_le_two_pow a)
      _ = _ := by simp only [← pow_mul, ← pow_add]; congr 2; ring
  have hm := power_bound hs A hall
  have hbig : (2 : ℕ) ^ ((2 ^ t) ^ 2) ≤
      2 ^ ((a + 2 * t * k) * (b * 2 ^ t)) := by
    rw [pow_mul (2 : ℕ) (a + 2 * t * k)]
    exact hm.trans (Nat.pow_le_pow_left hdom _)
  have hsmall : (a + 2 * t * k) * b < 2 ^ t := by
    have ha : a ≤ a * t := by simpa using Nat.mul_le_mul_left a ht1
    have hx : a + 2 * t * k ≤ (a + 2 * k) * t := by
      calc
        a + 2 * t * k ≤ a * t + 2 * t * k := Nat.add_le_add_right ha _
        _ = _ := by ring
    calc
      (a + 2 * t * k) * b ≤ ((a + 2 * k) * b) * t := by
        calc
          _ ≤ ((a + 2 * k) * t) * b := Nat.mul_le_mul_right _ hx
          _ = _ := by ring
      _ < t * t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = t ^ 2 := (pow_two t).symm
      _ ≤ 2 ^ t := square_le_pow_two t ht4
  have hlt : (a + 2 * t * k) * (b * 2 ^ t) < ((2 : ℕ) ^ t) ^ 2 := by
    rw [← mul_assoc, pow_two]
    exact Nat.mul_lt_mul_of_pos_right hsmall hpos
  exact (not_lt_of_ge hbig) ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)) hlt)

end DomainTradeoff
