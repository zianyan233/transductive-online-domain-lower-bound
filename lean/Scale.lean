module

public import Noise
public import Game
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! All size budgets as integer inequalities. In particular the existence
claims for hashes and labels have no uninstantiated probabilistic assumptions. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

theorem binom_first (a n : ℕ) :
    a^(n+1) + (n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (a^(n+1) + (n+1)*a^n)*(a+1) := by
        have z : a^(n+1+1)+(n+1+1)*a^(n+1)+(n+1)*a^n =
            (a^(n+1)+(n+1)*a^n)*(a+1) := by ring
        exact le_trans (Nat.le_add_right _ _) z.le
      _ ≤ (a+1)^(n+1)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (Nat.pow_succ _ _).symm

theorem bernoulli_charge {m : ℕ} (hm : 0 < m) : 2*(m-1)^m ≤ m^m := by
  cases m with
  | zero => omega
  | succ a =>
    have z : a^(a+1) ≤ (a+1)*a^a := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [Nat.succ_sub_one, two_mul]
    exact (Nat.add_le_add_left z _).trans (binom_first a a)

theorem square_room (k : ℕ) (hk : 16 ≤ k) : 3*(k*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h3 : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.pow_succ, show (k+1)*(k+1)=k*k+2*k+1 by ring]
    omega

theorem bulk_bound {h q R k : ℕ} (dim : h = k*k) (large : 16 ≤ k)
    (size : h*q ≤ 2^(7*k)) (rpos : 0 < R) :
    4*((h*q)^R * ((2^h)^R*2^R)) ≤ (2^(2*h))^R := by
  have lo := Nat.mul_le_mul_right k large
  have exp : 2 + (7*k + (h + 1)) ≤ 2*h := by omega
  have scale : 4*(h*q*(2^h*2)) ≤ 2^(2*h) := by
    calc
      _ ≤ 2^2 * (2^(7*k)*(2^h*2^1)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (2^h*2) size)
      _ = 2^(2+(7*k+(h+1))) := by
        rw [Nat.pow_add 2 2, Nat.pow_add 2 (7*k), Nat.pow_add 2 h]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) exp
  calc
    _ ≤ 4^R*((h*q)^R * ((2^h)^R*2^R)) :=
      Nat.mul_le_mul_right _ (by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) rpos)
    _ = (4*(h*q*(2^h*2)))^R := by simp only [Nat.mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left scale R

theorem noise_charge {m u R h : ℕ} (mp : 0 < m) (steps : u = 2*m*h) :
    (2^(2*h))^R * (m-1)^(R*u) ≤ m^(R*u) := by
  have split : R*u = m*(2*h*R) := by rw [steps]; ring
  rw [split, ←Nat.pow_mul, Nat.pow_mul (m-1) m, Nat.pow_mul m m, ←Nat.mul_pow]
  exact Nat.pow_le_pow_left (bernoulli_charge mp) _

theorem simple_budgets {h q m T R : ℕ}
    (Dpos : 0 < h*q) (rT : 2*T ≤ R)
    (mr : m * R ≤ q) (align : (2^(2*h))^R = m^(R*T))
    (bulk : 4*((h*q)^R * ((2^h)^R*2^R)) ≤ (2^(2*h))^R) :
    4 * ((h*q)^R * ((2^h)^R * R^(R*T))) ≤ q^(R*T) ∧
    4 * ((h*q)^(2*T)*(2^h)^R) ≤ m^(R*T) := by
  have basic : 4*((h*q)^R * (2^h)^R) ≤ m^(R*T) := by
    rw [←align]
    apply le_trans _ bulk
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  constructor
  · calc
      _ = (4*((h*q)^R * (2^h)^R)) * R^(R*T) := by ac_rfl
      _ ≤ m^(R*T) * R^(R*T) := Nat.mul_le_mul_right _ basic
      _ = (m*R)^(R*T) := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left mr _
  · exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right Dpos rT))).trans basic

theorem square_block {k : ℕ} (large : 16 ≤ k) :
    ∃ (H : Buckets (k*k) (2^(6*k))) (F : Labels (k*k) (2^(6*k))),
      Realizes H F ∧ Function.Injective F ∧
      ∀ xs : List (Point (k*k) (2^(6*k))), xs.Nodup → Win F (26*k) xs univ 0 := by
  let h := k*k
  let m := 2^k
  let R := 2^(2*k)
  let q := 2^(6*k)
  let T := 2*k
  let u := 2*m*h
  have kpos : 0 < k := by omega
  have hp : 0 < h := Nat.mul_pos kpos kpos
  have mp : 0 < m := Nat.two_pow_pos _
  have qp : 0 < q := Nat.two_pow_pos _
  have rp : 0 < R := Nat.two_pow_pos _
  have small : 3*h ≤ m := square_room k large
  have m2 : 2 ≤ m := by omega
  have : NeZero m := ⟨Nat.ne_of_gt mp⟩
  have hsmall : h ≤ m := by omega
  have mR : m*m = R := by
    unfold m R
    rw [←Nat.pow_add, two_mul]
  have hR : h ≤ R := hsmall.trans ((Nat.le_mul_of_pos_right _ mp).trans mR.le)
  have bound : u+h ≤ R := by
    have helper := Nat.mul_le_mul_right m small
    have posH := Nat.le_mul_of_pos_right h mp
    have z : u = 2*(h*m) := by unfold u; ring
    rw [Nat.mul_assoc] at helper
    omega
  have ts : 2*T ≤ R := by
    have t := Nat.mul_le_mul_right k large
    apply le_trans _ hR
    change 2*(2*k) ≤ k*k
    omega
  have mr : m*R ≤ q := by
    unfold m R q
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size : h*q ≤ 2^(7*k) := by
    apply le_trans (Nat.mul_le_mul_right _ hsmall)
    unfold m q
    rw [←Nat.pow_add, show k+6*k = 7*k by omega]
  have es : R*h ≤ 2^(3*k) := by
    apply le_trans (Nat.mul_le_mul_left _ hsmall)
    unfold R m
    rw [←Nat.pow_add, show 2*k+k = 3*k by omega]
  have align : (2^(2*h))^R = m^(R*T) := by
    unfold m T h
    rw [←Nat.pow_mul, ←Nat.pow_mul]
    congr 1
    ring
  have bulk := bulk_bound (h := h) rfl large size rp
  obtain ⟨bP,bA⟩ := simple_budgets (Nat.mul_pos hp qp) ts mr align bulk
  have bL : 4*((h*q)^R*((2^h)^R*2^R))*(m-1)^(R*u) ≤ m^(R*u) :=
    (Nat.mul_le_mul_right _ bulk).trans (noise_charge mp rfl)
  obtain ⟨H, sparse⟩ := hash_exists qp bP
  obtain ⟨F, real, full, cap⟩ := noise_exists H m2 bound bL bA
  have slots : R ≤ Fintype.card (Point h q) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ((Nat.le_mul_of_pos_left R mp).trans mr).trans
      (Nat.le_mul_of_pos_left q hp)
  exact ⟨H, F, real, path_separates H F real,
    block_game hp real sparse full cap rfl (le_refl R) es slots⟩

end Compressed

