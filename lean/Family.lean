module

public import Repeat
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

/-! On arbitrary finite domains, shattering is witnessed by a prefix-causal
query map, and the transductive game includes every realizable label sequence. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical
variable {h q d e cap spent : ℕ} {X : Type}

def fire (F : Path d → X → Bool) (V : Finset (Path d)) (x : X) (y : Bool) :=
  V.filter fun b => F b x = y

def Can (F : Path d → X → Bool) (cap : ℕ) : List X → Finset (Path d) → ℕ → Prop
  | [], _, a => a ≤ cap
  | x :: xs, V, a => ∃ g : Bool, ∀ y : Bool, (fire F V x y).Nonempty →
      Can F cap xs (fire F V x y) (a + loss g y)

def Tracks (F : Path d → X → Bool) : Prop :=
  ∃ Q : Path d → Fin d → X, (∀ b i, F b (Q b i) = b i) ∧
    ∀ b c i, (∀ j < i, b j = c j) → Q b i = Q c i

def Shatters (F : Path d → X → Bool) (e : ℕ) : Prop :=
  ∃ select : Path e → Path d, Tracks (fun b => F (select b))

def Good (d N cap : ℕ) : Prop :=
  ∃ (X : Type) (inst : Fintype X), @Fintype.card X inst = N ∧
    ∃ F : Path d → X → Bool, Tracks F ∧ ∀ xs, Can F cap xs univ 0

theorem tracks_injective {F : Path d → X → Bool} (real : Tracks F) :
    Function.Injective F := by
  obtain ⟨Q,hit,causal⟩ := real
  intro b c eq
  by_contra ne
  let D := univ.filter fun i => b i ≠ c i
  have non : D.Nonempty := by
    by_contra hd
    apply ne
    funext i
    by_contra hi
    exact hd ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image D id non
  have same : ∀ i < j, b i = c i := by
    intro i hi
    by_contra nd
    exact not_le.mpr hi (hmin i (mem_filter.mpr ⟨mem_univ i, nd⟩))
  apply (mem_filter.mp hj).2
  rw [← hit b j, eq, causal b c j same, hit c j]

theorem dimension_exact {F : Path d → X → Bool} (real : Tracks F) :
    Function.Injective F ∧ Shatters F d ∧ ∀ e, Shatters F e → e ≤ d := by
  refine ⟨tracks_injective real, ⟨id,real⟩, ?_⟩
  rintro e ⟨select,he⟩
  have inj : Function.Injective select := by
    intro b c eq
    exact tracks_injective he (congrArg F eq)
  have bound := Fintype.card_le_of_injective select inj
  simp only [Path, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem pull_game {F : Labels h q} (G : Path d → X → Bool)
    (select : Path d → Path h) (map : X → Point h q)
    (sim : ∀ b x, G b x = decide (map x ∈ F (select b)))
    (xs : List X) (U : Finset (Path h)) (V : Finset (Path d))
    (inside : ∀ b ∈ V, select b ∈ U) (play : Win F cap (xs.map map) U spent) :
    Can G cap xs V spent := by
  induction xs generalizing U V spent with
  | nil => exact play
  | cons x xs ih =>
    rw [List.map_cons, Win] at play
    obtain ⟨g,hg⟩ := play
    rw [Can]
    refine ⟨g, ?_⟩
    intro y hy
    have live : ∀ b ∈ fire G V x y, select b ∈ keep F U (map x) y := by
      intro b hb
      obtain ⟨vb,hit⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨inside _ vb, (sim b x).symm.trans hit⟩
    obtain ⟨a,ha⟩ := hy
    exact ih _ _ live (hg y ⟨select a, live _ ha⟩)

def extend (b : Path d) : Path h := fun i =>
  if hi : i.val < d then b ⟨i.val,hi⟩ else false

theorem shorten {k : ℕ} (large : 16 ≤ k) (short : d ≤ k*k) :
    Good d (d*2^(6*k)) (26*k) := by
  obtain ⟨H,F,real,_,play⟩ := all_announcements large
  let map : Point d (2^(6*k)) → Point (k*k) (2^(6*k)) :=
    fun x => (Fin.castLE short x.1, x.2)
  let G : Path d → Point d (2^(6*k)) → Bool := fun b x => decide (map x ∈ F (extend b))
  let Q : Path d → Fin d → Point d (2^(6*k)) :=
    fun b i => (i, H (key (extend b) (Fin.castLE short i)))
  refine ⟨Point d (2^(6*k)),inferInstance, ?_, G, ⟨Q,?_,?_⟩,?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro b i
    apply Bool.eq_iff_iff.mpr
    rw [show G b (Q b i) = decide (point H (extend b) (Fin.castLE short i) ∈ F (extend b)) by rfl,
      decide_eq_true_eq, real]
    simp only [extend, Fin.val_castLE, dif_pos i.isLt]
  · intro b c i eq
    change (i, H (key (extend b) (Fin.castLE short i))) = (i, H (key (extend c) (Fin.castLE short i)))
    refine Prod.ext rfl (congrArg H ?_)
    refine Prod.ext rfl ?_
    funext a
    by_cases ha : a < Fin.castLE short i
    · have hi : a.val < i.val := ha
      have hd := lt_trans hi i.isLt
      have he := eq ⟨a.val,hd⟩ hi
      simp only [key, if_pos ha, extend, dif_pos hd, he]
    · simp only [key, if_neg ha]
  · intro xs
    exact pull_game G extend map (fun _ _ => rfl) xs univ univ
      (fun _ _ => mem_univ _) (play _)

end Compressed
