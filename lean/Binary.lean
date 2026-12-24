/-
Independent recurrence used as a check. For nontrivial ground sets a
bipartition can pay its connectivity at the root, then recurse on each
of the two complementary contractions.
-/
import Completion
import CircuitCount
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


theorem partial_private (va : Valid M E R F) (s : A ⊆ E) :
    Share (M ／ (E \ A)) A (below R F A) F := by
  intro X
  have eq : below (below R F A) F X = below R F (A ∩ X) := by scopes
  rw [eq,private_loss M (sd_disj E A).sym X,split_un' s]
  exact va.share _

theorem complete_private (va : Valid M E R F) (sh : Short E R F t)
    (s : A ⊆ E) (ne : A ≠ ∅) (strict : A ≠ E) :
    HasTree (M ／ (E \ A)) A
      (t - n (above R F E) + ((M ／ (E \ A)) A - n (below R F A))) := by
  have sub : below R F A ⊆ R := fun _ m => m.1
  apply partial_complete _ _ (fun i m => (mem_below.mp m).2) (va.lam.sub sub)
    (partial_private va s)
  have d : Disj (below R F A) (above R F E) := by scopes
  have z := ancestor_bound sh (sub_refl E) (nonempty_of (show
    (Classical.choose (nonempty.mp ne)) ∈ E from s (Classical.choose_spec (nonempty.mp ne))))
  refine ⟨by omega,?_⟩
  intro x m
  have inc : above (below R F A) F {x} ∪ above R F E ⊆ above R F {x} := by scopes
  have row := n_mono inc
  have dj := d.shrink (show above (below R F A) F {x} ⊆ below R F A from fun _ a => a.1)
    (sub_refl _)
  rw [dj.add] at row
  have := sh.2 (s m)
  omega

theorem split_witness (tr : HasTree M E t) (big : 1 < n E) :
    ∃ A B, A ≠ ∅ ∧ B ≠ ∅ ∧ Disj A B ∧ A ∪ B = E ∧
      HasTree (M ／ B) A (t - connect M A B) ∧
      HasTree (M ／ A) B (t - connect M A B) := by
  obtain ⟨R,F,va,sh,fa⟩ := tr.trim
  have ne : E ≠ ∅ := by intro e; rw [e,n_zero] at big; omega
  obtain ⟨x,m⟩ := nonempty.mp ne
  obtain ⟨A,a,child⟩ := has_child va.lam big m
  have s := child.small
  have h := child.proper
  let B := E \ A
  have b : B ⊆ E := sub_sd _ _
  have u : B ≠ ∅ := by unfold B; sets
  have v : B ≠ E := by unfold B; sets
  have dj : Disj A B := (sd_disj E A).sym
  have eq : A ∪ B = E := split_un' s
  have flip : E \ B = A := by sets
  have parts : R ⊆ (below R F A ∪ below R F B) ∪ above R F E := by
    intro i hi
    by_cases e : F i = E
    · exact Or.inr ⟨hi,by rw [e]; exact sub_refl _⟩
    by_cases meet : Hit (F i) A
    · exact Or.inl (Or.inl ⟨hi,child.full i hi (fa i hi) e meet⟩)
    · exact Or.inl (Or.inr ⟨hi,by have := fa i hi; sets⟩)
  have total := n_mono parts
  rw [va.size] at total
  have t1 := n_un (below R F A ∪ below R F B) (above R F E)
  have t2 := n_un (below R F A) (below R F B)
  have l := complete_private va sh s (nonempty_of a) h
  have r := complete_private va sh b u v
  have pl := (partial_private va s).count
  have pr := (partial_private va b).count
  rw [flip] at r pr
  change HasTree (M ／ B) A (t - n (above R F E) + ((M ／ B) A - n (below R F A))) at l
  change n (below R F A) ≤ (M ／ B) A at pl
  have d1 : (M ／ B) A = M E - M B := by rw [con_r,un_comm,eq]
  have d2 : (M ／ A) B = M E - M A := by rw [con_r,eq]
  refine ⟨A,B,nonempty_of a,u,dj,eq,l.mono ?_,r.mono ?_⟩ <;>
    unfold connect <;> rw [eq] <;> omega

theorem binary_iff (big : 1 < n E) :
    HasTree M E t ↔
      ∃ A B, A ≠ ∅ ∧ B ≠ ∅ ∧ Disj A B ∧ A ∪ B = E ∧
        HasTree (M ／ B) A (t - connect M A B) ∧
        HasTree (M ／ A) B (t - connect M A B) := by
  refine ⟨fun tr => split_witness tr big,?_⟩
  rintro ⟨A,B,_,_,dj,eq,p,q⟩
  have z := prefix_join dj p q
  rw [eq] at z
  exact z.mono (by omega)

theorem subset_size (E : S α) (d : Int) (pos : 0 ≤ d) (le : d ≤ n E) :
    ∃ A, A ⊆ E ∧ n A = d := by
  obtain ⟨A,⟨s,b⟩,min⟩ := small_set (fun A => A ⊆ E ∧ d ≤ n A) E ⟨sub_refl _,le⟩
  refine ⟨A,s,?_⟩
  by_cases u : d = n A
  · exact u.symm
  have ne : A ≠ ∅ := by intro e; rw [e,n_zero] at b u; omega
  obtain ⟨i,m⟩ := nonempty.mp ne
  have e := min _ (sub_sd A {i}) ⟨sub_trans (sub_sd _ _) s,by rw [n_erase m]; omega⟩
  have := n_erase m
  rw [e] at this
  omega

theorem circuit_upper {H : Nat} (c : Circ M C) (size : n C ≤ (2 : Int)^H) :
    HasTree M C H := by
  induction H generalizing M C with
  | zero =>
    have := c.1
    have := c.pos
    rw [Int.pow_zero] at size
    exact tree_zero (by omega)
  | succ h ih =>
    rw [Int.pow_succ] at size
    by_cases low : n C ≤ (2 : Int)^h
    · exact (ih c low).mono (by omega)
    have pos := pow_two_bigger h
    obtain ⟨A,a,e⟩ := subset_size C ((2 : Int)^h) (by omega) (by omega)
    have ne : A ≠ ∅ := by intro g; rw [g,n_zero] at e; omega
    have proper : A ≠ C := by intro g; rw [g] at e; omega
    let B := C \ A
    have b : B ⊆ C := sub_sd _ _
    have bn : B ≠ C := by unfold B; sets
    have cb : Circ (M ／ A) B := c.contract a proper
    have ca := c.contract b bn
    have eq : A ∪ B = C := split_un' a
    rw [show C \ B = A by unfold B; sets] at ca
    have p := ih ca (Int.le_of_eq e)
    have q := ih cb (by unfold B; rw [n_sd a]; omega)
    have cost : connect M A B = 1 := by
      have f := c.proper a proper
      have g := c.proper b bn
      have card : n B = n C - n A := n_sd a
      have := c.1
      unfold Indep at f g
      unfold connect
      rw [eq]
      omega
    have joined := prefix_join (show Disj A B from (sd_disj _ _).sym) p q
    rw [cost,eq] at joined
    exact joined.mono (by omega)

theorem circuit_iff {H : Nat} (c : Circ M C) : HasTree M C H ↔ n C ≤ (2 : Int)^H :=
  ⟨fun t => circuit_bound t (sub_refl _) c, circuit_upper c⟩

end Depth.Oracle
