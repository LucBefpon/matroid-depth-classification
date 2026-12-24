/-
Rows can always be indexed inside the relevant label set. We use this
to give the private witness fresh indices before taking the union.
-/
import Splitting
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

open Classical in
noncomputable def move (F : α → S α) (u v : α) (i : α) :=
  if i = v then F u else F i

def chosen (R : S α) (F : α → S α) (P : S α → Prop) : S α :=
  fun i => i ∈ R ∧ P (F i)

omit [Ground α] in
theorem mem_chosen {P : S α → Prop} :
    i ∈ chosen R F P ↔ i ∈ R ∧ P (F i) := Iff.rfl

theorem move_count (p : i ∈ R) (q : j ∉ R)
    (F : α → S α) (f : S α → Prop) :
    n (chosen ((R \ {i}) ∪ {j}) (move F i j) f) = n (chosen R F f) := by
  have e : chosen (R \ {i}) (move F i j) f = chosen R F f \ {i} := by
    apply s_ext.mpr
    intro k
    by_cases h : k = j
    · subst k; simp [mem_chosen,q]
    · simp [mem_chosen,move,h]; grind only
  have u : chosen ((R \ {i}) ∪ {j}) (move F i j) f =
      chosen (R \ {i}) (move F i j) f ∪ chosen {j} (move F i j) f := by
    apply s_ext.mpr
    intro k
    simp only [mem_chosen,mem_un]
    grind only
  rw [u,e]
  by_cases h : f (F i)
  · have v : chosen {j} (move F i j) f = {j} := by
      apply s_ext.mpr
      intro k
      by_cases w : k = j
      · subst k; simp [mem_chosen,move,h]
      · simp [mem_chosen,w]
    have dj : Disj (chosen R F f \ {i}) {j} := by
      intro k m a; exact q ((mem_one.mp a) ▸ (mem_chosen.mp m.1).1)
    have g : i ∈ chosen R F f := ⟨p,h⟩
    rw [v,dj.add,n_erase g,n_one]; omega
  · have v : chosen {j} (move F i j) f = ∅ := by
      apply s_ext.mpr
      intro k
      by_cases w : k = j
      · subst k; simp [mem_chosen,move,h]
      · simp [mem_chosen,w]
    have u' : Disj (chosen R F f) {i} := by
      intro k m a; exact h ((mem_one.mp a) ▸ (mem_chosen.mp m).2)
    rw [v,un_empty,u'.sdiff]

theorem move_tree (va : Valid M E R F) (sh : Short E R F t)
    (p : i ∈ R) (q : j ∉ R) :
    Valid M E ((R \ {i}) ∪ {j}) (move F i j) ∧
    Short E ((R \ {i}) ∪ {j}) (move F i j) t := by
  have map : ∀ k, k ∈ (R \ {i}) ∪ {j} → ∃ a, a ∈ R ∧ move F i j k = F a := by
    intro k hk
    by_cases w : k = j
    · exact ⟨i,p,by simp [move,w]⟩
    · exact ⟨k, by sets, by simp [move,w]⟩
  refine ⟨⟨?_,?_,?_⟩,sh.1,?_⟩
  · intro k hk l hl
    obtain ⟨a,ha,ea⟩ := map k hk
    obtain ⟨b,hb,eb⟩ := map l hl
    rw [ea,eb]
    exact va.lam ha hb
  · have dj : Disj (R \ {i}) {j} := by sets
    rw [dj.add,n_one,n_erase p,va.size]; omega
  · intro X
    have a : n (below ((R \ {i}) ∪ {j}) (move F i j) X) = n (below R F X) :=
      move_count p q F (fun Y => Y ⊆ X)
    rw [a]; exact va.share X
  · intro x m
    have a : n (above ((R \ {i}) ∪ {j}) (move F i j) {x}) = n (above R F {x}) :=
      move_count p q F (fun Y => ({x} : S α) ⊆ Y)
    rw [a]; exact sh.2 m

theorem HasTree.reserve (tr : HasTree M E t) (enough : M E ≤ n A) :
    ∃ R F, R ⊆ A ∧ Valid M E R F ∧ Short E R F t := by
  obtain ⟨U,G,va,sh⟩ := tr
  obtain ⟨R,⟨F,vf,sf⟩,min⟩ := minimize
    (fun R => ∃ F, Valid M E R F ∧ Short E R F t)
    (fun R => n (R \ A)) 0 (fun R _ => n_nonneg _) U ⟨G,va,sh⟩
  refine ⟨R,F,?_,vf,sf⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,p,ha⟩ := not_sub bad
  have no : ¬ A ⊆ R := by
    intro s
    have e := eq_of_card s (show n R ≤ n A by rw [vf.size]; exact enough)
    exact bad (by rw [e]; exact sub_refl _)
  obtain ⟨j,k,q⟩ := not_sub no
  have u := min _ ⟨_,move_tree vf sf p q⟩
  rw [show ((R \ {i}) ∪ {j}) \ A = (R \ A) \ {i} by sets,
      n_erase (show i ∈ R \ A from ⟨p,ha⟩)] at u
  omega

theorem HasTree.normal (tr : HasTree M E t) :
    ∃ R F, R ⊆ E ∧ Valid M E R F ∧ Short E R F t ∧
      ∀ i, i ∈ R → F i ⊆ E := by
  obtain ⟨R,F,s,va,sh⟩ := tr.reserve (M.card E)
  refine ⟨R,fun i => F i ∩ E,s,va.trim,⟨sh.1,?_⟩,fun _ _ => by sets⟩
  intro x hx
  rw [show above R (fun i => F i ∩ E) {x} = above R F {x} by scopes]
  exact sh.2 hx

end Depth.Oracle
