/-
Split the rows between two summands using capacities. No representation
or choice of column vectors is involved.
-/
import Scopes
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

theorem share_empty (M : Mat α) (E : S α) (F : α → S α) :
    Share M E ∅ F := by
  intro X
  rw [show below (∅ : S α) F X = ∅ by scopes, n_zero]
  exact loss_nn _ _ _

theorem split_shares {R : S α} (l : Lam R F)
    (both : ∀ X, n (below R F X) ≤ loss M A X + loss N B X) :
    ∃ P, P ⊆ R ∧ Share M A P F ∧ Share N B (R \ P) F := by
  by_cases ne : R = ∅
  · subst R
    exact ⟨∅,sub_refl _,share_empty _ _ _,by rw [empty_sd]; exact share_empty _ _ _⟩
  obtain ⟨v,a,b⟩ := maximal_row F ne
  have sm : ∀ X, n (below (R \ {v}) F X) ≤ loss M A X + loss N B X :=
    fun X => Int.le_trans (n_mono (below_sub (sub_sd R {v}) F X)) (both X)
  obtain ⟨P,s,h1,h2⟩ := split_shares (l.sub (sub_sd R {v})) sm
  let Q := (R \ {v}) \ P
  have sq : Q ⊆ R \ {v} := sub_sd _ _
  have dj : Disj (below P F (F v)) (below Q F (F v)) := by unfold Q; scopes
  have eq : below P F (F v) ∪ below Q F (F v) = below R F (F v) \ {v} := by
    unfold Q; scopes
  have k := dj.add
  rw [eq,n_erase (show v ∈ below R F (F v) from ⟨a,sub_refl _⟩)] at k
  have g := both (F v)
  by_cases u : n (below P F (F v)) < loss M A (F v)
  · refine ⟨P ∪ {v}, by sets, share_insert l a b s h1 u, ?_⟩
    rw [show R \ (P ∪ {v}) = (R \ {v}) \ P by sets]
    exact h2
  · have u' : n (below Q F (F v)) < loss N B (F v) := by omega
    refine ⟨P,sub_trans s (sub_sd _ _),h1,?_⟩
    have add := share_insert l a b sq h2 u'
    rwa [show Q ∪ {v} = R \ P by unfold Q; sets] at add
termination_by (n R).toNat
decreasing_by have := n_erase a; have := n_nonneg (R \ {v}); omega

theorem split_loss (M : Mat α) (s : A ⊆ E) (X : S α) :
    loss M E X ≤ loss M A X + loss (M ／ A) (E \ A) X := by
  have g := M.sm A (E \ X)
  rw [show A ∩ (E \ X) = A \ X by sets] at g
  unfold loss
  rw [con_r, con_r, split_un' s, show A ∪ ((E \ A) \ X) = A ∪ (E \ X) by sets]
  omega

theorem Valid.split (va : Valid M E R F) (s : A ⊆ E) :
    ∃ P, P ⊆ R ∧ Valid M A P F ∧ Valid (M ／ A) (E \ A) (R \ P) F := by
  obtain ⟨P,u,h1,h2⟩ := split_shares va.lam
    (fun X => Int.le_trans (va.share X) (split_loss M s X))
  have eq : M E = M A + (M ／ A) (E \ A) := by rw [con_r,split_un' s]; omega
  have f := n_sd u
  have c := va.size
  have k := h1.count
  have j := h2.count
  exact ⟨P,u,⟨va.lam.sub u, by omega,h1⟩,⟨va.lam.sub (sub_sd _ _), by omega,h2⟩⟩

theorem HasTree.restrict (tr : HasTree M E t) (s : A ⊆ E) : HasTree M A t := by
  obtain ⟨R,F,va,sh⟩ := tr
  obtain ⟨P,u,p,_⟩ := va.split s
  exact ⟨P,F,p,sh.sub s u⟩

theorem HasTree.contract (tr : HasTree M E t) (s : A ⊆ E) :
    HasTree (M ／ A) (E \ A) t := by
  obtain ⟨R,F,va,sh⟩ := tr
  obtain ⟨P,_,_,q⟩ := va.split s
  exact ⟨R \ P,F,q,sh.sub (sub_sd _ _) (sub_sd _ _)⟩

theorem HasTree.nonneg (tr : HasTree M E t) : 0 ≤ t := by
  obtain ⟨_,_,_,sh⟩ := tr
  exact sh.1

theorem Valid.trim (va : Valid M E R F) :
    Valid M E R (fun i => F i ∩ E) := by
  refine ⟨?_,va.size,share_of_cover va.size ?_⟩
  · intro i hi j hj hit
    rcases va.lam hi hj (show Hit (F i) (F j) by sets) with u|u
    · left; sets
    · right; sets
  · intro Y s
    rw [show paths R (fun i => F i ∩ E) Y = paths R F Y by scopes]
    exact va.cover s

theorem HasTree.trim (tr : HasTree M E t) :
    ∃ R F, Valid M E R F ∧ Short E R F t ∧ ∀ i, i ∈ R → F i ⊆ E := by
  obtain ⟨R,F,va,sh⟩ := tr
  refine ⟨R,fun i => F i ∩ E, va.trim, ⟨sh.1,?_⟩,fun i _ => by sets⟩
  intro x hx
  rw [show above R (fun i => F i ∩ E) {x} = above R F {x} by scopes]
  exact sh.2 hx

theorem Valid.privatePart (va : Valid M D R F)
    (base : B ⊆ D) (sub : D ⊆ E) (inc : C ⊆ D)
    (summ : Summ (M ／ B) (E \ B) C) :
    ∃ P, P ⊆ R ∧ Valid M (D \ C) P F ∧ Valid (M ／ B) C (R \ P) F := by
  obtain ⟨P,s,b,c⟩ := va.split (sub_sd D C)
  rw [show D \ (D \ C) = C by sets] at c
  have eq := (summ.2.symm.sub (show (D \ C) \ B ⊆ (E \ B) \ C by sets)
    (sub_refl _)).eqOn
  rw [con_con,show B ∪ ((D \ C) \ B) = D \ C by have := summ.1; sets] at eq
  exact ⟨P,s,b,c.eqOn eq⟩

end Depth.Oracle
