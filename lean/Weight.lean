module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! The integer-scaled majority algorithm; no analytic logarithms or real rounding. -/

@[expose] public section
namespace Compressed

open Finset

variable {ι : Type} {E : Finset ι} {m n b : ℕ}

def mass (E : Finset ι) (w : ι → ℕ) : ℕ := ∑ e ∈ E, w e

def votes (E : Finset ι) (w : ι → ℕ) (v : ι → Bool) (y : Bool) : ℕ :=
  ∑ e ∈ E, if v e = y then w e else 0

def majority (E : Finset ι) (w : ι → ℕ) (v : ι → Bool) : Bool :=
  decide (mass E w < 2 * votes E w v true)

def reward (w : ι → ℕ) (v : ι → Bool) (y : Bool) (e : ι) : ℕ :=
  if v e = y then 2 * w e else w e

def loss (guess truth : Bool) : ℕ := if guess = truth then 0 else 1

theorem votes_sum (E : Finset ι) (w : ι → ℕ) (v : ι → Bool) :
    votes E w v true + votes E w v false = mass E w := by
  unfold votes mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases v i <;> simp

theorem vote_cap (E : Finset ι) (w : ι → ℕ) (v : ι → Bool)
    (y : Bool) (h : majority E w v ≠ y) :
    2 * votes E w v y ≤ mass E w := by
  have total := votes_sum E w v
  cases y with
  | false =>
    have a : mass E w < 2 * votes E w v true := by
      by_contra hn
      exact h (decide_eq_false hn)
    omega
  | true =>
    by_contra hn
    exact h (decide_eq_true (by omega : mass E w < 2 * votes E w v true))

theorem step_mass (E : Finset ι) (w : ι → ℕ) (v : ι → Bool) (y : Bool) :
    mass E (reward w v y) = mass E w + votes E w v y := by
  unfold mass votes reward
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases eq : v i = y
  · simp only [if_pos eq, two_mul]
  · simp only [if_neg eq, add_zero]

theorem mass_cost (E : Finset ι) (w : ι → ℕ) (v : ι → Bool) (y : Bool) :
    4 ^ loss (majority E w v) y * mass E (reward w v y) ≤
      3 ^ loss (majority E w v) y * 2 * mass E w := by
  rw [step_mass]
  by_cases h : majority E w v = y
  · have total := votes_sum E w v
    simp only [loss, if_pos h, pow_zero, one_mul]
    cases y <;> omega
  · have cap := vote_cap E w v y h
    simp only [loss, if_neg h, pow_one]
    omega

def Potential (E : Finset ι) (n m : ℕ) (w : ι → ℕ) : Prop :=
  4^m * mass E w ≤ 3^m * E.card * 2^n

theorem initial_mass (E : Finset ι) : Potential E 0 0 (fun _ => 1) := by
  simp [Potential, mass]

theorem advance_mass {w : ι → ℕ} (v : ι → Bool) (y : Bool)
    (prev : Potential E n m w) :
    Potential E (n+1) (m + loss (majority E w v) y) (reward w v y) := by
  let a := loss (majority E w v) y
  change 4^(m+a) * mass E (reward w v y) ≤ 3^(m+a) * E.card * 2^(n+1)
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_succ]
  calc
    _ = 4^m * (4^a * mass E (reward w v y)) := by ac_rfl
    _ ≤ 4^m * (3^a * 2 * mass E w) := Nat.mul_le_mul_left _ (mass_cost E w v y)
    _ = (3^a * 2) * (4^m * mass E w) := by ac_rfl
    _ ≤ (3^a * 2) * (3^m * E.card * 2^n) := Nat.mul_le_mul_left _ prev
    _ = _ := by ac_rfl

theorem reward_error (old : ℕ) (w : ι → ℕ) (v : ι → Bool) (y : Bool)
    (e : ι) (prev : w e * 2^old = 2^n) :
    reward w v y e * 2^(old + loss (v e) y) = 2^(n+1) := by
  by_cases eq : v e = y
  · simp only [reward, loss, if_pos eq, add_zero, Nat.pow_succ, ←prev]
    ac_rfl
  · simp only [reward, loss, if_neg eq, Nat.pow_succ, ←prev]
    ac_rfl

theorem ratio_cost (bound : 4^m ≤ 3^m * 2^b) : m ≤ 3*b := by
  by_contra h
  have p : 3^(3*b)*2^b ≤ 4^(3*b) := by
    rw [Nat.pow_mul, ←Nat.mul_pow, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (by omega : 3*b+1 ≤ m)
  rw [hs, Nat.pow_add 4 (3*b+1) s, Nat.pow_add 3 (3*b+1) s,
    Nat.pow_succ 4 (3*b), Nat.pow_succ 3 (3*b)] at bound
  have aux : 3^s ≤ 4^s := Nat.pow_le_pow_left (by decide) _
  have sm : 3^(3*b)*3*3^s*2^b < 4^(3*b)*4*4^s := by
    calc
      _ = (3^(3*b)*2^b)*3^s*3 := by ac_rfl
      _ ≤ (4^(3*b)*4^s)*3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul p aux)
      _ < (4^(3*b)*4^s)*4 := Nat.mul_lt_mul_of_pos_left (by decide)
          (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      _ = _ := by ac_rfl
  exact (not_lt_of_ge bound) sm

theorem weighted_bound {w : ι → ℕ} {a t : ℕ}
    (pot : Potential E n m w) (num : E.card ≤ 2^a)
    (best : ∃ e ∈ E, 2^n ≤ w e * 2^t) :
    m ≤ 3*(a+t) := by
  obtain ⟨e, he, hbest⟩ := best
  have sw : w e ≤ mass E w :=
    single_le_sum (f := w) (fun _ _ => Nat.zero_le _) he
  have final : 2^n ≤ mass E w * 2^t := hbest.trans (Nat.mul_le_mul_right _ sw)
  apply ratio_cost
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  calc
    _ ≤ 4^m * (mass E w * 2^t) := Nat.mul_le_mul_left _ final
    _ = (4^m * mass E w) * 2^t := by ac_rfl
    _ ≤ (3^m * E.card * 2^n) * 2^t := Nat.mul_le_mul_right _ pot
    _ ≤ (3^m * 2^a * 2^n) * 2^t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ num))
    _ = _ := by simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

end Compressed

