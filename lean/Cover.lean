module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-! A shattered tree may alias incomparable nodes. Freshness is tested on the
unhashed prefix; a prototype stops *before* its last shared query. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

abbrev Path (h : ℕ) := Fin h → Bool
abbrev Node (h : ℕ) := Fin h × Path h
abbrev Point (h q : ℕ) := Fin h × Fin q
abbrev Buckets (h q : ℕ) := Node h → Fin q
abbrev Labels (h q : ℕ) := Path h → Finset (Point h q)
abbrev Index (h : ℕ) := Path h × Fin h

variable {h q T R : ℕ}

def key (b : Path h) (i : Fin h) : Node h :=
  (i, fun j => if j < i then b j else false)

def point (H : Buckets h q) (b : Path h) (i : Fin h) : Point h q :=
  (i, H (key b i))

noncomputable def trace (H : Buckets h q) (b : Path h) : Finset (Point h q) :=
  univ.image (point H b)

def Realizes (H : Buckets h q) (F : Labels h q) : Prop :=
  ∀ b i, point H b i ∈ F b ↔ b i = true

def Shared (C : Finset (Path h)) (b : Path h) (i : Fin h) : Prop :=
  ∃ c ∈ C, key b i = key c i

noncomputable def fresh (H : Buckets h q) (S : Finset (Point h q))
    (C : Finset (Path h)) (b : Path h) : Finset (Fin h) :=
  univ.filter fun i => point H b i ∈ S ∧ ¬ Shared C b i

noncomputable def earlier (f : ℕ → Path h) (n : ℕ) : Finset (Path h) :=
  (range n).image f

def Packed (H : Buckets h q) (S : Finset (Point h q)) (T R : ℕ) : Prop :=
  ∃ f : ℕ → Path h, ∀ n < R, T ≤ (fresh H S (earlier f n) (f n)).card

def Sparse (H : Buckets h q) (T R : ℕ) : Prop :=
  ∀ S : Finset (Point h q), S.card = R → ¬Packed H S T R

noncomputable def proto (H : Buckets h q) (e : Index h) : Finset (Point h q) :=
  (univ.filter fun i => i < e.2 ∧ e.1 i = true).image (point H e.1)

noncomputable def missed (H : Buckets h q) (F : Labels h q) (S : Finset (Point h q))
    (b : Path h) (e : Index h) : Finset (Point h q) :=
  ((S ∩ trace H b) ∩ F b) \ proto H e

def Fits (H : Buckets h q) (F : Labels h q) (S : Finset (Point h q))
    (T : ℕ) (b : Path h) (e : Index h) : Prop :=
  proto H e ⊆ F b ∧ (missed H F S b e).card ≤ T

theorem key_agrees {b c : Path h} {i j : Fin h} (eq : key b j = key c j)
    (lt : i < j) : b i = c i ∧ key b i = key c i := by
  have agree : ∀ a < j, b a = c a := by
    intro a ha
    have l := congrFun (congrArg Prod.snd eq) a
    simpa only [key, if_pos ha] using l
  refine ⟨agree i lt, Prod.ext rfl ?_⟩
  funext a
  by_cases ha : a < i
  · simp only [key, if_pos ha, agree a (lt_trans ha lt)]
  · simp only [key, if_neg ha]

theorem path_separates (H : Buckets h q) (F : Labels h q)
    (real : Realizes H F) : Function.Injective F := by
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
  have k : key b j = key c j := by
    refine Prod.ext rfl ?_
    funext i
    by_cases lt : i < j
    · have same : b i = c i := by
        by_contra nd
        exact not_le.mpr lt (hmin i (mem_filter.mpr ⟨mem_univ i, nd⟩))
      simp only [key, if_pos lt, same]
    · simp only [key, if_neg lt]
  have p : point H b j = point H c j := Prod.ext rfl (congrArg H k)
  have a := real b j
  rw [eq, p, real c j] at a
  apply (mem_filter.mp hj).2
  exact Bool.eq_iff_iff.mpr a.symm

theorem greedy {H : Buckets h q} {S : Finset (Point h q)}
    (no : ¬Packed H S T R) :
    ∃ C : Finset (Path h), C.Nonempty ∧ C.card ≤ R ∧
      ∀ b, (fresh H S C b).card < T := by
  by_contra none
  have step : ∀ n ≤ R, ∃ f : ℕ → Path h,
      ∀ i < n, T ≤ (fresh H S (earlier f i) (f i)).card := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ _ => false, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ n ih =>
      intro hn
      obtain ⟨f, hf⟩ := ih (by omega)
      let C := earlier f n
      have hc : C.card ≤ n := card_image_le.trans (by rw [card_range])
      have ex : ∃ b, T ≤ (fresh H S C b).card := by
        by_contra bad
        apply none
        let a : Path h := fun _ => false
        refine ⟨insert a C, insert_nonempty _ _, (card_insert_le a C).trans (by omega), ?_⟩
        intro b
        have small : (fresh H S C b).card < T := lt_of_not_ge (fun g => bad ⟨b, g⟩)
        apply lt_of_le_of_lt (card_le_card ?_) small
        intro i hi
        obtain ⟨hu, hx, hfresh⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨hu, hx, ?_⟩
        rintro ⟨c, hmem, eq⟩
        exact hfresh ⟨c, mem_insert_of_mem hmem, eq⟩
      obtain ⟨b, hb⟩ := ex
      let g : ℕ → Path h := fun i => if i < n then f i else b
      have old : ∀ i ≤ n, earlier g i = earlier f i := by
        intro i hi
        apply image_congr
        intro j hj
        exact if_pos (lt_of_lt_of_le (mem_range.mp hj) hi)
      refine ⟨g, ?_⟩
      intro i hi
      rw [old i (by omega)]
      by_cases lt : i < n
      · rw [show g i = f i from if_pos lt]
        exact hf i lt
      · have eq : i = n := by omega
        subst i
        rw [show g n = b from if_neg (lt_irrefl _)]
        exact hb
  exact no (step R (le_refl _))

theorem prefix_cover {H : Buckets h q} {F : Labels h q} {S : Finset (Point h q)}
    {C : Finset (Path h)} (hpos : 0 < h) (non : C.Nonempty) (real : Realizes H F)
    (maximal : ∀ b, (fresh H S C b).card < T) (b : Path h) :
    ∃ e ∈ C ×ˢ (univ : Finset (Fin h)), Fits H F S T b e := by
  let A := univ.filter (Shared C b)
  have ha : A.Nonempty := by
    obtain ⟨c, hc⟩ := non
    let z : Fin h := ⟨0, hpos⟩
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, c, hc, Prod.ext rfl ?_⟩⟩
    funext i
    have hnot : ¬i < z := Nat.not_lt_zero i.val
    simp only [key, if_neg hnot]
  obtain ⟨j, hj, hmax⟩ := exists_max_image A id ha
  obtain ⟨c, hc, kj⟩ := (mem_filter.mp hj).2
  have pt : ∀ i < j, point H b i = point H c i := by
    intro i lt
    exact Prod.ext rfl (congrArg H (key_agrees kj lt).2)
  refine ⟨(c,j), mem_product.mpr ⟨hc, mem_univ _⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨_, lt, bit⟩ := mem_filter.mp hi
    rw [←pt i lt, real, (key_agrees kj lt).1]
    exact bit
  · have bound : missed H F S b (c,j) ⊆
        (insert j (fresh H S C b)).image (point H b) := by
      intro x hx
      obtain ⟨hm, hex⟩ := mem_sdiff.mp hx
      obtain ⟨hm, hf⟩ := mem_inter.mp hm
      obtain ⟨hs, hp⟩ := mem_inter.mp hm
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      refine mem_image.mpr ⟨i, ?_, rfl⟩
      rcases lt_trichotomy i j with lt|eq|gt
      · apply False.elim
        apply hex
        have cb : c i = true := (key_agrees kj lt).1.symm.trans ((real b i).mp hf)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, lt, cb⟩, (pt i lt).symm⟩
      · exact mem_insert.mpr (Or.inl eq)
      · apply mem_insert_of_mem
        refine mem_filter.mpr ⟨mem_univ _, hs, ?_⟩
        intro hi
        exact not_le.mpr gt (hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    exact (card_le_card bound).trans (card_image_le.trans
      ((card_insert_le _ _).trans (Nat.succ_le_of_lt (maximal b))))

end Compressed

