/-
Clusters and children in a laminar family. A strict child is either a
maximal proper scope or a singleton label outside all such scopes.
-/
import Batch
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def Cluster (E R : S α) (F : α → S α) (X : S α) :=
  X = E ∨ ∃ i, i ∈ R ∧ X = F i

structure Child (R : S α) (F : α → S α) (X Y : S α) : Prop where
  small : Y ⊆ X
  proper : Y ≠ X
  type : (∃ x, Y = {x}) ∨ ∃ i, i ∈ R ∧ Y = F i
  full : ∀ i, i ∈ R → F i ⊆ X → F i ≠ X → Hit (F i) Y → F i ⊆ Y

structure Siblings (R : S α) (F : α → S α) (X I : S α) (D : α → S α) :
    Prop where
  root : ∀ i, i ∈ I → i ∈ D i
  child : ∀ i, i ∈ I → Child R F X (D i)
  dis : ∀ i, i ∈ I → ∀ j, j ∈ I → i ≠ j → Disj (D i) (D j)

variable {D : α → S α}

omit [Ground α] in
theorem Cluster.test (c : Cluster E R F X) (l : Lam R F)
    (s : ∀ i, i ∈ R → F i ⊆ E) (m : i ∈ R) (hit : Hit (F i) X) :
    F i ⊆ X ∨ X ⊆ F i := by
  rcases c with eq|⟨j,hj,eq⟩
  · subst X; exact Or.inl (s i m)
  · subst X; exact l m hj hit

omit [Ground α] in
theorem Child.touch (a : Child R F X Y) (b : Child R F X Z) (hit : Hit Y Z) :
    Y ⊆ Z := by
  rcases a.type with ⟨x,e⟩|⟨i,m,e⟩
  · sets
  · subst Y
    exact b.full i m a.small a.proper hit

omit [Ground α] in
theorem Siblings.sub (fam : Siblings R F X I D) (s : J ⊆ I) :
    Siblings R F X J D :=
  ⟨fun i h => fam.root i (s h),fun i h => fam.child i (s h),
    fun i m j p => fam.dis i (s m) j (s p)⟩

omit [Ground α] in
theorem Siblings.scope (fam : Siblings R F X I D) : joined D I ⊆ X := by
  intro x m
  obtain ⟨i,p,q⟩ := mem_join.mp m
  exact (fam.child i p).small q

omit [Ground α] in
theorem Siblings.erase (fam : Siblings R F X I D) (m : i ∈ I) :
    joined D (I \ {i}) = joined D I \ D i := by
  apply s_ext.mpr
  intro x
  constructor
  · intro p
    obtain ⟨j,u,v⟩ := mem_join.mp p
    exact ⟨⟨j,u.1,v⟩,fun z => fam.dis j u.1 i m u.2 v z⟩
  · intro p
    obtain ⟨j,u,v⟩ := mem_join.mp p.1
    exact ⟨j,⟨u,fun q => p.2 ((mem_one.mp q) ▸ v)⟩,v⟩

theorem has_child (lam : Lam R F) (big : 1 < n X) (m : x ∈ X) :
    ∃ Y, x ∈ Y ∧ Child R F X Y := by
  have one : ({x} : S α) ≠ X := by intro e; rw [← e,n_one] at big; omega
  let p : S α → Prop := fun Y => x ∈ Y ∧ Y ⊆ X ∧ Y ≠ X ∧
      ((∃ y, Y = {y}) ∨ ∃ i, i ∈ R ∧ Y = F i)
  have base : p {x} := ⟨rfl,one_sub m,one,Or.inl ⟨x,rfl⟩⟩
  obtain ⟨Y,⟨a,b,c,d⟩,max⟩ := large_set p {x} base
  refine ⟨Y,a,⟨b,c,d,?_⟩⟩
  intro i h u ne hit
  have cmp : F i ⊆ Y ∨ Y ⊆ F i := by
    rcases d with ⟨y,e⟩|⟨j,q,e⟩
    · right; sets
    · subst Y; exact lam h q hit
  rcases cmp with s|s
  · exact s
  · have k := max (F i) ⟨s a,u,ne,Or.inr ⟨i,h,rfl⟩⟩
    rw [eq_of_card s k]
    exact sub_refl _

theorem partition (lam : Lam R F) (big : 1 < n X) :
    ∃ I D, Siblings R F X I D ∧ joined D I = X := by
  have aux : ∀ i, ∃ Y, i ∈ X → i ∈ Y ∧ Child R F X Y := by
    intro i
    by_cases h : i ∈ X
    · obtain ⟨Y,p⟩ := has_child lam big h
      exact ⟨Y,fun _ => p⟩
    · exact ⟨∅,fun m => False.elim (h m)⟩
  let D := fun i => Classical.choose (aux i)
  have g : ∀ i, i ∈ X → i ∈ D i ∧ Child R F X (D i) :=
    fun i => Classical.choose_spec (aux i)
  have cover : X ⊆ joined D X := fun i h => ⟨i,h,(g i h).1⟩
  obtain ⟨I,⟨s,v⟩,min⟩ := small_set (fun I => I ⊆ X ∧ X ⊆ joined D I)
    X ⟨sub_refl _,cover⟩
  have h : Siblings R F X I D := by
    refine ⟨fun i m => (g i (s m)).1,fun i m => (g i (s m)).2,?_⟩
    intro i a j b ne x p q
    have sub := (g i (s a)).2.touch (g j (s b)).2 ⟨x,p,q⟩
    have less : X ⊆ joined D (I \ {i}) := by
      intro y t
      obtain ⟨k,m,w⟩ := mem_join.mp (v t)
      by_cases e : k = i
      · subst k
        exact ⟨j,⟨b,Ne.symm ne⟩,sub w⟩
      · exact ⟨k,⟨m,e⟩,w⟩
    have eq := min _ (sub_sd I {i}) ⟨sub_trans (sub_sd _ _) s,less⟩
    have := n_erase a
    rw [eq] at this; omega
  exact ⟨I,D,h,sub_anti h.scope v⟩

theorem join_size (D : α → S α) (d : Int) {I : S α}
    (s : ∀ i, i ∈ I → n (D i) ≤ d) :
    n (joined D I) ≤ n I * d := by
  by_cases ne : I = ∅
  · have eq : joined D I = ∅ := by apply s_ext.mpr; intro x; simp [mem_join,ne]
    rw [eq,ne,n_zero,Int.zero_mul]
    omega
  obtain ⟨i,m⟩ := nonempty.mp ne
  have ih := join_size D d (I := I \ {i}) (fun j p => s j p.1)
  have eq := join_insert D (I \ {i}) i
  rw [split_one m] at eq
  have a := n_un (joined D (I \ {i})) (D i)
  have := s i m
  rw [eq]
  rw [n_erase m,Int.sub_mul,Int.one_mul] at ih
  omega
termination_by (n I).toNat
decreasing_by have := n_erase m; have := n_nonneg (I \ {i}); omega

end Depth.Oracle
