/-
Locate a direct sum by protecting children. The potential here is the
capacity of all remaining children minus their number of internal rows.
Each protection step decreases it by at least one.
-/
import Children
import Components
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {D : α → S α}

def internal (R : S α) (F D : α → S α) (I : S α) : S α :=
  fun v => v ∈ R ∧ ∃ i, i ∈ I ∧ F v ⊆ D i

def slack (M : Mat α) (E R : S α) (F D : α → S α) (I : S α) :=
  loss M E (joined D I) - n (internal R F D I)

omit [Ground α] in
theorem mem_internal : v ∈ internal R F D I ↔ v ∈ R ∧ ∃ i, i ∈ I ∧ F v ⊆ D i :=
  Iff.rfl

theorem slack_nn (va : Valid M E R F) (D : α → S α) (I : S α) :
    0 ≤ slack M E R F D I := by
  have sub : internal R F D I ⊆ below R F (joined D I) := by
    intro v m
    obtain ⟨p,i,q,r⟩ := mem_internal.mp m
    exact ⟨p,fun _ u => ⟨i,q,r u⟩⟩
  have := n_mono sub
  have := va.share (joined D I)
  unfold slack
  omega

theorem Siblings.erase_rows (fam : Siblings R F X I D)
    (va : Valid M E R F) (m : i ∈ I) :
    n (internal R F D (I \ {i})) + n (below R F (D i)) = n (internal R F D I) := by
  have dis : Disj (internal R F D (I \ {i})) (below R F (D i)) := by
    intro v p q
    obtain ⟨a,j,h,s⟩ := mem_internal.mp p
    obtain ⟨x,_,b⟩ := va.share.edge_hits a
    exact fam.dis j h.1 i m h.2 (s b) (q.2 b)
  have eq : internal R F D (I \ {i}) ∪ below R F (D i) = internal R F D I := by
    apply s_ext.mpr; intro v
    simp only [mem_un,mem_internal,mem_below,mem_sd,mem_one]
    grind only
  rw [← dis.add,eq]

theorem Siblings.path_bound (fam : Siblings R F X I D)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (cl : Cluster E R F X) (s : X ⊆ E) :
    M (joined D I) ≤ n (above R F X) + n (internal R F D I) := by
  have inc : paths R F (joined D I) ⊆ above R F X ∪ internal R F D I := by
    intro v m
    obtain ⟨a,x,u,y⟩ := mem_paths.mp m
    obtain ⟨i,h,b⟩ := mem_join.mp u
    by_cases c : X ⊆ F v
    · exact Or.inl ⟨a,c⟩
    have p := (cl.test va.lam fa a ⟨x,y,(fam.child i h).small b⟩).resolve_right c
    have q : F v ≠ X := fun e => c (by rw [e]; exact sub_refl _)
    exact Or.inr ⟨a,i,h,(fam.child i h).full v a p q ⟨x,y,b⟩⟩
  exact Int.le_trans (va.cover (sub_trans fam.scope s)) (Int.le_trans (n_mono inc) (n_un _ _))

theorem Siblings.budgets (fam : Siblings R F X I D)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (cl : Cluster E R F X) (s : X ⊆ E) :
    slack M E R F D I ≤ n (above R F X) ∧
    M (joined D I) - (M ／ (E \ joined D I)) (joined D I) ≤ n (above R F X) := by
  have p := fam.path_bound va fa cl s
  have a := con_le M (E \ joined D I) (joined D I)
  have b := slack_nn va D I
  unfold slack loss at *
  rw [con_r,split_un (sub_trans fam.scope s)] at a ⊢
  omega

theorem Siblings.summand (fam : Siblings R F X I D)
    (va : Valid M E R F) (s : X ⊆ E)
    (m : i ∈ I) (stop : slack M E R F D I ≤ slack M E R F D (I \ {i})) :
    Summ (M ／ (E \ joined D I)) (joined D I) (D i) := by
  have child : D i ⊆ joined D I := fun _ h => ⟨i,m,h⟩
  have a := sub_trans fam.scope s
  have b := sub_trans child a
  have k := fam.erase_rows va m
  have q := va.share (D i)
  unfold slack loss at *
  rw [fam.erase m] at stop
  apply (summ_iff child).mpr
  rw [con_r, con_r, con_r, split_un a,
    show (E \ joined D I) ∪ (joined D I \ D i) = E \ D i by sets,
    show (E \ joined D I) ∪ D i = E \ (joined D I \ D i) by sets]
  omega

theorem Siblings.protect (fam : Siblings R F X I D)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (cl : Cluster E R F X) (s : X ⊆ E) :
    ∃ J, J ⊆ I ∧ n I ≤ n J + n (above R F X) ∧
      ∀ i, i ∈ J → Summ (M ／ (E \ joined D J)) (joined D J) (D i) := by
  let p : S α → Prop := fun J =>
    J ⊆ I ∧ n I - n J + slack M E R F D J ≤ n (above R F X)
  have init : p I := ⟨sub_refl _,by have := (fam.budgets va fa cl s).1; omega⟩
  obtain ⟨J,⟨a,b⟩,low⟩ := minimize p (slack M E R F D) 0 (fun J _ => slack_nn va D J) I init
  refine ⟨J,a,by have := slack_nn va D J; omega,?_⟩
  intro i m
  apply (fam.sub a).summand va s m
  by_cases ok : slack M E R F D J ≤ slack M E R F D (J \ {i})
  · exact ok
  · exact low _ ⟨sub_trans (sub_sd _ _) a,by rw [n_erase m]; omega⟩

theorem Siblings.choose_parts (fam : Siblings R F X I D) (s : X ⊆ E)
    (M : Mat α) (summ : ∀ i, i ∈ I → Summ (M ／ (E \ joined D I)) (joined D I) (D i)) :
    ∃ C, Parts M E (E \ joined D I) I C := by
  let B := E \ joined D I
  have eq : E \ B = joined D I := by
    have := sub_trans fam.scope s
    unfold B; sets
  have aux : ∀ i, ∃ W, i ∈ I → i ∈ W ∧ Comp (M ／ B) (joined D I) W := by
    intro i
    by_cases h : i ∈ I
    · obtain ⟨W,w⟩ := exists_comp (M ／ B)
        (show i ∈ joined D I from ⟨i,h,fam.root i h⟩)
      exact ⟨W,fun _ => w⟩
    · exact ⟨∅,fun m => False.elim (h m)⟩
  let C := fun i => Classical.choose (aux i)
  have g : ∀ i, i ∈ I → i ∈ C i ∧ Comp (M ／ B) (joined D I) (C i) :=
    fun i => Classical.choose_spec (aux i)
  have u : ∀ i, i ∈ I → C i ⊆ D i := by
    intro i m
    exact Components.inside (g i m).2.2 (g i m).2.1.1
      (summ i m) ⟨i,(g i m).1,fam.root i m⟩
  refine ⟨C,sub_sd _ _,?_,?_⟩
  · intro i m
    change Comp (M ／ B) (E \ B) (C i)
    rw [eq]
    exact (g i m).2
  · exact fun i m j p ne => (fam.dis i m j p ne).shrink (u i m) (u j p)

end Depth.Oracle
