module

public import Count
public import Cover
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-! Encoding a bad ordered packing by its announced points, paths, and
point indices. Each point index determines the level and the bucket. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

variable {h q T R : ℕ}

abbrev Pair (R T : ℕ) := Fin R × Fin T
abbrev BadCode (h q R T : ℕ) :=
  (Fin R → Point h q) × (Fin R → Path h) × (Pair R T → Fin R)

def address (w : BadCode h q R T) (i : Pair R T) := w.1 (w.2.2 i)
def tag (w : BadCode h q R T) (i : Pair R T) :=
  key (w.2.1 i.1) (address w i).1

noncomputable def hashEvent (w : BadCode h q R T) : Finset (Buckets h q) :=
  univ.filter fun H => Function.Injective (tag w) ∧
    ∀ i, H (tag w i) = (address w i).2

theorem fresh_inj (f : ℕ → Path h) (u : Fin R → Fin T → Fin h)
    (inj : ∀ r, Function.Injective (u r))
    (new : ∀ r t, ¬ Shared (earlier f r.val) (f r.val) (u r t)) :
    Function.Injective (fun i : Pair R T => key (f i.1.val) (u i.1 i.2)) := by
  rintro ⟨r,t⟩ ⟨s,v⟩ eq
  change key (f r.val) (u r t) = key (f s.val) (u s v) at eq
  have level : u r t = u s v := congrArg Prod.fst eq
  rcases lt_trichotomy r s with rs|rs|rs
  · have mem : f r.val ∈ earlier f s.val :=
      mem_image.mpr ⟨r.val, mem_range.mpr rs, rfl⟩
    rw [level] at eq
    exact False.elim (new s v ⟨f r.val, mem, eq.symm⟩)
  · subst s
    exact Prod.ext rfl (inj r level)
  · have mem : f s.val ∈ earlier f r.val :=
      mem_image.mpr ⟨s.val, mem_range.mpr rs, rfl⟩
    rw [←level] at eq
    exact False.elim (new r t ⟨f s.val, mem, eq⟩)

theorem record_packing {H : Buckets h q} {S : Finset (Point h q)}
    (size : S.card = R) (packed : Packed H S T R) :
    ∃ w : BadCode h q R T, H ∈ hashEvent w := by
  obtain ⟨f, large⟩ := packed
  obtain ⟨s, _, surj⟩ := enumerate size
  have slots : ∀ r : Fin R, ∃ g : Fin T → Fin h, Function.Injective g ∧
      ∀ t, g t ∈ fresh H S (earlier f r.val) (f r.val) := by
    intro r
    exact choose_distinct (large r.val r.isLt)
  choose u inj mem using slots
  have freshAll : ∀ r t, ¬ Shared (earlier f r.val) (f r.val) (u r t) :=
    fun r t => (mem_filter.mp (mem r t)).2.2
  have hits : ∀ i : Pair R T, ∃ z : Fin R, s z = point H (f i.1.val) (u i.1 i.2) := by
    intro i
    have good := (mem_filter.mp (mem i.1 i.2)).2.1
    rw [←surj] at good
    obtain ⟨z, _, eq⟩ := mem_image.mp good
    exact ⟨z, eq⟩
  choose names named using hits
  let w : BadCode h q R T := (s,fun r => f r.val,names)
  have loc : ∀ i : Pair R T, address w i = point H (f i.1.val) (u i.1 i.2) := named
  have keys : tag w = (fun i : Pair R T => key (f i.1.val) (u i.1 i.2)) := by
    funext i
    unfold tag
    rw [loc i]
    rfl
  refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · rw [keys]
    exact fresh_inj f u inj freshAll
  · intro i
    rw [keys, loc i]
    rfl

theorem hash_rectangle (w : BadCode h q R T) (non : (hashEvent w).Nonempty) :
    Rectangle (hashEvent w) (R*T) 1 := by
  obtain ⟨H, mem⟩ := non
  obtain ⟨_, inj, values⟩ := mem_filter.mp mem
  refine ⟨univ.image (tag w), ?_, (fun x => {H x}), ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · intro x _
    exact le_of_eq (card_singleton _)
  · intro G hg x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (((mem_filter.mp hg).2.2 i).trans (values i).symm)

theorem hash_exists (pos : 0 < q)
    (budget : 4 * ((h*q)^R * ((2^h)^R * R^(R*T))) ≤ q^(R*T)) :
    ∃ H : Buckets h q, Sparse H T R := by
  let U := (univ : Finset (Buckets h q)).filter fun H => ¬ Sparse H T R
  have bad : ∀ H ∈ U, ∃ w : BadCode h q R T, H ∈ hashEvent w := by
    intro H member
    by_contra hn
    apply (mem_filter.mp member).2
    intro S size packed
    exact hn (record_packing size packed)
  have card : Fintype.card (BadCode h q R T) = (h*q)^R * ((2^h)^R * R^(R*T)) := by
    simp only [BadCode, Pair, Point, Path, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have cap : 4*U.card ≤ Fintype.card (Buckets h q) := by
    apply union_count hashEvent (by rw [Fintype.card_fin]; exact pos) bad hash_rectangle
    rw [card, Fintype.card_fin, one_pow, Nat.mul_one]
    exact budget
  have room : 0 < Fintype.card (Buckets h q) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos pos
  obtain ⟨H, good⟩ := avoid (U := U) room (by omega)
  exact ⟨H, by
    by_contra hn
    exact good (mem_filter.mpr ⟨mem_univ _, hn⟩)⟩

end Compressed

