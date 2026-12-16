module

public import Decoder
public import Packing
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-! Conditional on any node hashes, use uniform m-ary symbols, with symbol 0
giving the off-path positive label. A fixed witness leaves few assignments. -/

@[expose] public section
namespace Compressed

open Finset
open scoped Classical

abbrev Noise (h q m : ℕ) := (Path h × Point h q) → Fin m
abbrev FullCode (h q R : ℕ) := (Fin R → Point h q) × (Fin R → Path h) × (Fin R → Bool)
abbrev AlarmCode (h q T R : ℕ) := (Fin (2*T) → Point h q) × (Fin R → Path h)

variable {h q R T u : ℕ}

theorem off_slots (H : Buckets h q) (S : Finset (Point h q))
    {b : Fin R → Path h} (inj : Function.Injective b)
    (room : ∀ r, u ≤ (S \ trace H (b r)).card) :
    ∃ J : Finset (Path h × Point h q), J.card = R*u ∧
    ∀ c ∈ J, ∃ r, c.1 = b r ∧ c.2 ∈ S \ trace H (b r) := by
  choose loc unique inside using fun r => choose_distinct (room r)
  let f : Pair R u → Path h × Point h q := fun i => (b i.1, loc i.1 i.2)
  have hf : Function.Injective f := by
    rintro ⟨r,t⟩ ⟨s,v⟩ eq
    have a : b r = b s := congrArg Prod.fst eq
    have rs := inj a
    subst s
    have c : loc r t = loc r v := congrArg Prod.snd eq
    exact Prod.ext rfl (unique r c)
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨i.1, rfl, inside i.1 i.2⟩

variable {m : ℕ} [NeZero m]

noncomputable def fill (H : Buckets h q) (N : Noise h q m) : Labels h q :=
  fun b => univ.filter fun x =>
    if x ∈ trace H b then b x.1 = true else N (b,x) = 0

theorem fill_path (H : Buckets h q) (N : Noise h q m) : Realizes H (fill H N) := by
  intro b i
  have a : point H b i ∈ trace H b := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  simp only [fill, mem_filter, mem_univ, true_and, if_pos a]
  rfl

theorem fill_off (H : Buckets h q) (N : Noise h q m) (b : Path h)
    {x : Point h q} (off : x ∉ trace H b) :
    x ∈ fill H N b ↔ N (b,x) = 0 := by
  simp only [fill, mem_filter, mem_univ, true_and, if_neg off]

noncomputable def fullEvent (H : Buckets h q) (w : FullCode h q R) :
    Finset (Noise h q m) :=
  univ.filter fun N =>
    (univ.image w.1).card = R ∧ Function.Injective w.2.1 ∧
    ∀ r i, w.1 i ∈ fill H N (w.2.1 r) ↔ w.2.2 i = true

noncomputable def alarmEvent (H : Buckets h q) (w : AlarmCode h q T R) :
    Finset (Noise h q m) :=
  univ.filter fun N =>
    (univ.image w.1).card = 2*T ∧ Function.Injective w.2 ∧
    ∀ r, univ.image w.1 ⊆ fill H N (w.2 r) ∧
      ((univ.image w.1) ∩ trace H (w.2 r)).card ≤ T

theorem record_full {H : Buckets h q} {N : Noise h q m}
    (bad : ¬SmallFull (fill H N) R) :
    ∃ w : FullCode h q R, N ∈ fullEvent H w := by
  by_contra none
  apply bad
  intro S Y size
  by_contra large
  obtain ⟨s, _, eq⟩ := enumerate size
  obtain ⟨b, inj, hv⟩ := choose_distinct (le_of_not_gt large)
  let w : FullCode h q R := (s,b,fun i => decide (s i ∈ Y))
  apply none
  refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_, inj, ?_⟩⟩
  · exact congrArg Finset.card eq |>.trans size
  · intro r i
    change s i ∈ fill H N (b r) ↔ decide (s i ∈ Y) = true
    have idx : s i ∈ S := eq ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have seen := (mem_filter.mp (hv r)).2
    rw [decide_eq_true_eq, ←seen, mem_inter]
    exact ⟨fun h => ⟨idx, h⟩, fun h => h.2⟩

theorem record_alarm {H : Buckets h q} {N : Noise h q m}
    (bad : ¬SmallAlarm H (fill H N) T R) :
    ∃ w : AlarmCode h q T R, N ∈ alarmEvent H w := by
  by_contra none
  apply bad
  intro A size
  by_contra large
  obtain ⟨s, _, eq⟩ := enumerate size
  obtain ⟨b, inj, hv⟩ := choose_distinct (le_of_not_gt large)
  apply none
  refine ⟨(s,b), mem_filter.mpr ⟨mem_univ _, ?_, inj, ?_⟩⟩
  · exact congrArg Finset.card eq |>.trans size
  · intro r
    have seen := (mem_filter.mp (hv r)).2
    rw [←eq] at seen
    exact seen

theorem full_rectangle (H : Buckets h q) (w : FullCode h q R)
    (m2 : 2 ≤ m) (room : u+h ≤ R) (non : (fullEvent (m := m) H w).Nonempty) :
    Rectangle (fullEvent (m := m) H w) (R*u) (m-1) := by
  obtain ⟨N, hn⟩ := non
  obtain ⟨_, size, inj, labels⟩ := mem_filter.mp hn
  have many : ∀ r, u ≤ (univ.image w.1 \ trace H (w.2.1 r)).card := by
    intro r
    have ht : (trace H (w.2.1 r)).card ≤ h := by
      unfold trace
      apply card_image_le.trans
      rw [card_univ, Fintype.card_fin]
    have ls := card_le_card_sdiff_add_card (s := univ.image w.1) (t := trace H (w.2.1 r))
    omega
  obtain ⟨J, js, jf⟩ := off_slots H _ inj many
  let L := fun c => if N c = 0 then ({0} : Finset (Fin m)) else univ.erase 0
  refine ⟨J, js, L, ?_, ?_⟩
  · intro c _
    unfold L
    split
    · rw [card_singleton]
      omega
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · intro M hm c hc
    obtain ⟨r, eq, sub⟩ := jf c hc
    obtain ⟨hit, off⟩ := mem_sdiff.mp sub
    obtain ⟨i, _, hi⟩ := mem_image.mp hit
    have pc : (w.2.1 r, w.1 i) = c := Prod.ext eq.symm hi
    have valid : w.1 i ∉ trace H (w.2.1 r) := hi.symm ▸ off
    have u1 := labels r i
    have u2 := (mem_filter.mp hm).2.2.2 r i
    rw [fill_off H N _ valid, pc] at u1
    rw [fill_off H M _ valid, pc] at u2
    have iff0 := u2.trans u1.symm
    by_cases val : N c = 0
    · rw [show L c = ({0} : Finset (Fin m)) from if_pos val]
      exact mem_singleton.mpr (iff0.mpr val)
    · rw [show L c = univ.erase 0 from if_neg val]
      exact mem_erase.mpr ⟨fun z => val (iff0.mp z), mem_univ _⟩

theorem alarm_rectangle (H : Buckets h q) (w : AlarmCode h q T R)
    (non : (alarmEvent (m := m) H w).Nonempty) :
    Rectangle (alarmEvent (m := m) H w) (R*T) 1 := by
  obtain ⟨N, hn⟩ := non
  obtain ⟨_, size, inj, good⟩ := mem_filter.mp hn
  have many : ∀ r, T ≤ (univ.image w.1 \ trace H (w.2 r)).card := by
    intro r
    have lim := (good r).2
    have eq := card_sdiff_add_card_inter (univ.image w.1) (trace H (w.2 r))
    omega
  obtain ⟨J, js, jf⟩ := off_slots H _ inj many
  refine ⟨J, js, fun _ => {0}, fun _ _ => le_of_eq (card_singleton _), ?_⟩
  intro M hm c hc
  obtain ⟨r, eq, sub⟩ := jf c hc
  obtain ⟨hit, off⟩ := mem_sdiff.mp sub
  have label := ((mem_filter.mp hm).2.2.2 r).1 hit
  have val := (fill_off H M _ off).mp label
  rw [show (w.2 r, c.2) = c by exact Prod.ext eq.symm rfl] at val
  exact mem_singleton.mpr val

theorem noise_exists (H : Buckets h q) (m2 : 2 ≤ m) (room : u+h ≤ R)
    (bL : 4*((h*q)^R*((2^h)^R*2^R))*(m-1)^(R*u) ≤ m^(R*u))
    (bA : 4*((h*q)^(2*T)*(2^h)^R) ≤ m^(R*T)) :
    ∃ F : Labels h q, Realizes H F ∧ SmallFull F R ∧ SmallAlarm H F T R := by
  let U := (univ : Finset (Noise h q m)).filter fun N => ¬SmallFull (fill H N) R
  let V := (univ : Finset (Noise h q m)).filter fun N => ¬SmallAlarm H (fill H N) T R
  have pos : 0 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have countL : 4*U.card ≤ Fintype.card (Noise h q m) := by
    apply union_count (fullEvent (h := h) (q := q) (m := m) (R := R) H) pos
      (fun _ hn => record_full (mem_filter.mp hn).2) (fun w => full_rectangle H w m2 room)
    simpa only [FullCode, Point, Path, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool] using bL
  have countA : 4*V.card ≤ Fintype.card (Noise h q m) := by
    apply union_count (alarmEvent (h := h) (q := q) (m := m) (T := T) (R := R) H) pos
      (fun _ hn => record_alarm (mem_filter.mp hn).2) (fun w => alarm_rectangle H w)
    simpa only [AlarmCode, Point, Path, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, one_pow, Nat.mul_one] using bA
  have all : 0 < Fintype.card (Noise h q m) := by
    rw [Fintype.card_fun]
    exact Nat.pow_pos pos
  have both := card_union_le U V
  obtain ⟨N, good⟩ := avoid (U := U ∪ V) all (by omega)
  refine ⟨fill H N, fill_path _ _, ?_, ?_⟩
  · by_contra bad
    exact good (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, bad⟩)))
  · by_contra bad
    exact good (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, bad⟩)))

end Compressed

