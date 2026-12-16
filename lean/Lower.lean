module

public import Budget
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! An integer weighted version of the classical mistake-set lower bound.
The domain-independent square-root lower bound is proved in Tradeoff. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {d N cap spent m n : ℕ} {X : Type}

theorem weighted_encoding {F : Path d → X → Bool} (pos : 0 < m) (xs : List X)
    (V : Finset (Path d))
    (sep : ∀ b ∈ V, ∀ c ∈ V, (∀ x ∈ xs, F b x = F c x) → b = c)
    (play : Can F cap xs V spent) :
    V.card * m^spent * m^xs.length ≤ (m+1)^xs.length * m^cap := by
  induction xs generalizing V spent with
  | nil =>
    have one : V.card ≤ 1 := card_le_one.mpr (fun a ha b hb => sep a ha b hb (by simp))
    have lim : spent ≤ cap := play
    simp only [List.length_nil,pow_zero,one_mul,mul_one]
    exact (Nat.mul_le_mul_right _ one).trans (by
      rw [one_mul]
      exact Nat.pow_le_pow_right pos lim)
  | cons x xs ih =>
    rw [Can] at play
    obtain ⟨g,hg⟩ := play
    have branch (y : Bool) :
        (fire F V x y).card * m^(spent+loss g y) * m^xs.length ≤ (m+1)^xs.length*m^cap := by
      by_cases hx : (fire F V x y).Nonempty
      · refine ih _ ?_ (hg y hx)
        intro b hb c hc eq
        obtain ⟨hb,eb⟩ := mem_filter.mp hb
        obtain ⟨hc,ec⟩ := mem_filter.mp hc
        apply sep b hb c hc
        intro z hz
        rcases List.mem_cons.mp hz with h|h
        · subst z
          exact eb.trans ec.symm
        · exact eq z h
      · simp [not_nonempty_iff_eq_empty.mp hx]
    have split : (fire F V x g).card + (fire F V x (!g)).card = V.card := by
      have eq : fire F V x (!g) = V.filter (fun b => ¬ F b x = g) := by
        unfold fire
        apply filter_congr
        intro b _
        cases g <;> cases F b x <;> decide
      rw [eq]
      exact card_filter_add_card_filter_not (s := V) (fun b => F b x = g)
    have ok := branch g
    have err := branch (!g)
    have ng : g ≠ !g := by cases g <;> decide
    rw [loss,if_pos rfl,Nat.add_zero] at ok
    rw [loss,if_neg ng,Nat.pow_succ] at err
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ (m+1),←split]
    calc
      _ = ((fire F V x g).card * m^spent * m^xs.length)*m +
          (fire F V x (!g)).card * (m^spent*m)*m^xs.length := by ring
      _ ≤ ((m+1)^xs.length*m^cap)*m + (m+1)^xs.length*m^cap :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ok) err
      _ = _ := by ring

theorem class_encoding (g : Good d N cap) (pos : 0 < m) :
    2^d*m^N ≤ (m+1)^N*m^cap := by
  obtain ⟨X,inst,card,F,real,play⟩ := g
  have inj := tracks_injective real
  have sep : ∀ b ∈ (univ : Finset (Path d)), ∀ c ∈ (univ : Finset (Path d)),
      (∀ x ∈ (univ : Finset X).toList, F b x = F c x) → b = c := by
    intro b _ c _ eq
    apply inj
    funext x
    exact eq x (by simp)
  have z := weighted_encoding pos _ _ sep (play _)
  simpa only [length_toList,card_univ,card,Path,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,pow_zero,mul_one] using z

theorem reciprocal_bernoulli (hn : n ≤ m) :
    (m+1-n)*(m+1)^n ≤ (m+1)*m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have bound : (m+1-(n+1))*(m+1) ≤ (m+1-n)*m := by
      have e : m+1-n = (m+1-(n+1))+1 := by omega
      rw [e,Nat.mul_add,Nat.add_mul,mul_one,one_mul]
      omega
    rw [Nat.pow_succ,Nat.pow_succ m]
    calc
      _ = ((m+1-(n+1))*(m+1))*(m+1)^n := by ac_rfl
      _ ≤ ((m+1-n)*m)*(m+1)^n := Nat.mul_le_mul_right _ bound
      _ = ((m+1-n)*(m+1)^n)*m := by ac_rfl
      _ ≤ ((m+1)*m^n)*m := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ac_rfl

theorem ratio_half (hn : 2*n ≤ m) : (m+1)^n ≤ 2*m^n := by
  have bound := reciprocal_bernoulli (show n ≤ m by omega)
  apply Nat.le_of_mul_le_mul_left (c := m+1-n) _ (by omega)
  exact bound.trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega))

theorem ratio_small {a : ℕ} (hp : 0 < m) (ha : 2*a ≤ m) (hn : 2*N ≤ a*d) :
    (m+1)^(2*N) ≤ 2^d*m^(2*N) := by
  have large : (m+1)^(a*d) ≤ 2^d*m^(a*d) := by
    rw [Nat.pow_mul,Nat.pow_mul m a,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (ratio_half ha) _
  let t := a*d-2*N
  have eq : a*d = 2*N+t := by unfold t; omega
  rw [eq,Nat.pow_add,Nat.pow_add m,← Nat.mul_assoc] at large
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^t from Nat.pow_pos hp)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) t)).trans large

theorem coding_log (g : Good d N cap) (dp : 0 < d) :
    d ≤ 2 * (Nat.log 2 (1+N/d) + 3) * cap := by
  let l := Nat.log 2 (1+N/d)
  let a := 2^(l+2)
  let m := 2^(l+3)
  have pos : 0 < m := Nat.two_pow_pos _
  have ah : 2*a ≤ m := by
    unfold m a
    rw [Nat.pow_succ 2 (l+2), Nat.mul_comm]
  have hn : 2*N ≤ a*d := by
    have low : N/d < 2^(l+1) :=
      lt_trans (Nat.lt_add_of_pos_left (by decide : 0 < 1))
        (Nat.lt_pow_succ_log_self (by decide) _)
    have le := Nat.mul_le_mul_left 2 (Nat.lt_mul_of_div_lt low dp).le
    unfold a
    rw [Nat.pow_succ 2 (l+1)]
    exact le.trans_eq (by ac_rfl)
  have bound := ratio_small pos ah hn
  have code := Nat.pow_le_pow_left (class_encoding g pos) 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul 2 d 2,←Nat.pow_mul m N 2,
    ←Nat.pow_mul (m+1) N 2,←Nat.pow_mul m cap 2,Nat.mul_comm N 2] at code
  have chain := code.trans (Nat.mul_le_mul_right _ bound)
  have powers : 2^(d*2) ≤ 2^d*m^(cap*2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^(2*N) from Nat.pow_pos pos)
    exact chain.trans_eq (Nat.mul_right_comm _ _ _)
  unfold m at powers
  rw [←Nat.pow_mul,←Nat.pow_add] at powers
  have be := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers
  change d ≤ 2*(l+3)*cap
  have eq : (l+3)*(cap*2) = 2*(l+3)*cap := by ac_rfl
  omega

end Compressed
