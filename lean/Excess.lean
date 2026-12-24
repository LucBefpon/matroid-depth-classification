/-
The excess of a union of components equals its rank loss under
contraction of the exterior. It is a weight for the selection lemma.
-/
import Basic
import Exceptions
import Select
import Graft
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def joined (C : α → S α) (I : S α) : S α :=
  fun x => ∃ i, i ∈ I ∧ x ∈ C i

def excess (M : Mat α) (B : S α) (C : α → S α) (I : S α) :=
  M (joined C I) - (M ／ B) (joined C I)

variable {C : α → S α}

omit [Ground α] in
theorem mem_join : x ∈ joined C I ↔ ∃ i, i ∈ I ∧ x ∈ C i := Iff.rfl

omit [Ground α] in
theorem join_sub (C : α → S α) (u : I ⊆ J) : joined C I ⊆ joined C J := by
  intro x m
  obtain ⟨i,a,b⟩ := mem_join.mp m
  exact ⟨i,u a,b⟩

omit [Ground α] in
theorem join_insert (C : α → S α) (I : S α) (i : α) :
    joined C (I ∪ {i}) = joined C I ∪ C i := by
  apply s_ext.mpr
  intro x
  simp only [mem_join,mem_un,mem_one]
  grind only

theorem Parts.scope (fam : Parts M E B I C) (a : J ⊆ I) :
    joined C J ⊆ E \ B := by
  intro x m
  obtain ⟨i,u,v⟩ := mem_join.mp m
  exact (fam.comp i (a u)).1.1 v

theorem Parts.avoids (fam : Parts M E B I C) (a : J ⊆ I) (p : i ∈ I)
    (miss : i ∉ J) : joined C J ⊆ (E \ B) \ C i := by
  intro x m
  refine ⟨fam.scope a m,?_⟩
  obtain ⟨j,u,v⟩ := mem_join.mp m
  exact fun h => fam.dis j (a u) i p (by intro e; subst j; contradiction) v h

theorem Parts.gain (fam : Parts M E B I C) (a : J ⊆ I) (p : i ∈ I)
    (miss : i ∉ J) :
    excess M B C (J ∪ {i}) - excess M B C J =
      (M ／ joined C J) (C i) - (M ／ B) (C i) := by
  have s : Skew (M ／ B) (joined C J) (C i) :=
    (fam.comp i p).1.2.symm.sub (fam.avoids a p miss) (sub_refl _)
  unfold Skew at s
  unfold excess
  rw [join_insert,s,con_r M (joined C J)]
  omega

theorem Parts.weight (fam : Parts M E B I C) :
    Weight (excess M B C) I := by
  refine ⟨?_,?_,?_⟩
  · intro J _
    unfold excess
    have := con_le M B (joined C J)
    omega
  · intro X Y a _
    exact con_loss M B (join_sub C a)
  · intro X Y a b i m q h
    have g := fam.gain b m q
    have f := fam.gain (sub_trans a b) m (fun r => q (a r))
    have := con_anti M (join_sub C a) (C i)
    omega

theorem Parts.private_eq (fam : Parts M E B I C) (m : i ∈ I)
    (s : B ⊆ D) (t : D ⊆ E \ C i) :
    EqOn (M ／ D) (M ／ B) (C i) := by
  have eq := ((fam.comp i m).1.2.symm.sub
    (show D \ B ⊆ (E \ B) \ C i by sets) (sub_refl _)).eqOn
  rwa [con_con,split_un' s] at eq

/-- A row needing the omitted component forces a flat missing that
component. Every retained index outside the flat must meet the row. -/
theorem Parts.need_flat (fam : Parts M E B I C) (a : J ⊆ I)
    (m : i ∈ I) (miss : i ∉ J)
    (s : B ⊆ D) (t : D ⊆ E \ C i)
    (inc : ∀ j, j ∈ J → C j ⊆ D)
    (req : w ∈ Need M D (C i) R F) :
    ∃ P, Flat (excess M B C) I P ∧ i ∉ P ∧
      ∀ j, j ∈ J → j ∉ P → Hit (C j) (F w) := by
  let A : S α := fun j => j ∈ J ∧ ¬Hit (C j) (F w)
  have u : A ⊆ J := fun _ h => h.1
  have v := sub_trans u a
  have z : joined C A ⊆ D \ F w := by
    intro x h
    obtain ⟨j,p,q⟩ := mem_join.mp h
    exact ⟨inc j p.1 q,fun c => p.2 ⟨x,q,c⟩⟩
  have add := fam.gain v m (fun h => miss (u h))
  have more : (M ／ D) (C i) < (M ／ (D \ F w)) (C i) := req.2
  rw [fam.private_eq m s t (sub_refl _)] at more
  have := con_anti M z (C i)
  have gt : excess M B C A < excess M B C (A ∪ {i}) := by omega
  obtain ⟨P,p,q,l⟩ := fam.weight.complete v gt
  exact ⟨P,p,l,fun j hj np => Classical.byContradiction (fun no => np (q ⟨hj,no⟩))⟩

end Depth.Oracle
