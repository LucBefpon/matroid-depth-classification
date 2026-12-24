/-
Complete a partial laminar witness by adding the missing full scopes.
In particular two complementary contracted trees can be joined by a
common prefix whose length is the connectivity of the cut.
-/
import Minors
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

theorem partial_complete (M : Mat α) (E : S α)
    {R : S α} {F : α → S α} {t : Int}
    (fa : ∀ i, i ∈ R → F i ⊆ E)
    (lam : Lam R F) (share : Share M E R F) (sh : Short E R F t) :
    HasTree M E (t + (M E - n R)) := by
  have le := share.count
  by_cases eq : n R = M E
  · exact HasTree.mono (show HasTree M E t from ⟨R,F,⟨lam,eq,share⟩,sh⟩) (by omega)
  have no : ¬ E ⊆ R := by
    intro sub
    have := M.card E
    have := n_mono sub
    omega
  obtain ⟨i,m,p⟩ := not_sub no
  have dj : Disj R {i} := by sets
  let G := top F E i
  have new : G i = E := by simp [G,top]
  have old : ∀ j, j ∈ R → G j = F j := by
    intro j a
    have ne : j ≠ i := by sets
    simp [G,top,ne]
  have all : ∀ j, j ∈ R ∪ {i} → G j ⊆ E := by
    intro j b
    rcases mem_un.mp b with a|a
    · rw [old j a]; exact fa j a
    · rw [mem_one.mp a,new]; exact sub_refl _
  have l : Lam (R ∪ {i}) G := by
    intro j a k b
    rcases mem_un.mp a with q|q
    · rcases mem_un.mp b with r|r
      · rw [old j q,old k r]; exact lam q r
      · rw [mem_one.mp r,new]; exact fun _ => Or.inl (all j a)
    · rw [mem_one.mp q,new]; exact fun _ => Or.inr (all k b)
  have shr : Share M E R G := by
    intro X
    have e : below R G X = below R F X := by
      apply s_ext.mpr; intro j
      by_cases a : j ∈ R
      · rw [mem_below,mem_below,old j a]
      · simp [a]
    rw [e]; exact share X
  have sg : Share M E (R ∪ {i}) G := by
    apply share_insert l (show i ∈ R ∪ {i} from Or.inr rfl) _ _ shr
    · rw [new]
      have u := n_mono (show below R G E ⊆ R from fun _ a => a.1)
      unfold loss
      rw [show E \ E = ∅ by sets,M.zero]
      omega
    · intro j a _
      rw [new]; exact all j a
    · sets
  have height : Short E (R ∪ {i}) G (t+1) := by
    refine ⟨by have := sh.1; omega,?_⟩
    intro x h
    have s : above (R ∪ {i}) G {x} ⊆ above R F {x} ∪ {i} := by
      intro j a
      obtain ⟨q,r⟩ := mem_above.mp a
      rcases mem_un.mp q with q|q
      · rw [old j q] at r
        exact Or.inl ⟨q,r⟩
      · exact Or.inr q
    have := n_mono s
    have b := n_un (above R F {x}) {i}
    rw [n_one] at b
    have := sh.2 h
    omega
  have u := partial_complete M E all l sg height
  exact u.mono (by rw [dj.add,n_one]; omega)
termination_by (M E - n R).toNat
decreasing_by rw [dj.add,n_one]; omega

/-- A contraction from the complementary side agrees exactly with
the ambient local capacities on a branch. -/
theorem private_loss (M : Mat α) (dj : Disj A B) (X : S α) :
    loss (M ／ B) A X = loss M (A ∪ B) (A ∩ X) := by
  unfold loss
  rw [con_r,con_r,un_comm B A,show B ∪ (A \ X) = (A ∪ B) \ (A ∩ X) by sets]
  omega

def connect (M : Mat α) (A B : S α) := M A + M B - M (A ∪ B)

theorem prefix_join (dj : Disj A B) (p : HasTree (M ／ B) A t)
    (q : HasTree (M ／ A) B t) : HasTree M (A ∪ B) (t + connect M A B) := by
  obtain ⟨R,F,s,va,sh,fa⟩ := p.normal
  obtain ⟨U,G,w,pr,ps,ga⟩ := q.normal
  have rows := dj.shrink s w
  let K := graft R ∅ B F G
  have left : ∀ i, i ∈ R → K i = F i := by
    intro i m
    unfold K
    rw [graft_left m]
    growth
  have right : ∀ i, i ∈ U → K i = G i :=
    fun _ m => graft_right (fun b => rows b m) _ _ _ _
  have l : Lam (R ∪ U) K := graft_lam dj rows fa ga va.lam pr.lam
    (fun _ a => False.elim (mem_nil a)) (fun _ a => False.elim (mem_nil a))
  have h : Short (A ∪ B) (R ∪ U) K t :=
    graft_short dj rows fa ga sh ps (by rw [n_zero]; omega)
  have sub : ∀ i, i ∈ R ∪ U → K i ⊆ A ∪ B := by
    intro i m
    rcases mem_un.mp m with a|a
    · rw [left i a]; exact sub_trans (fa i a) (sub_left _ _)
    · rw [right i a]; exact sub_trans (ga i a) (sub_right _ _)
  have shr : Share M (A ∪ B) (R ∪ U) K := by
    intro X
    have inc : below (R ∪ U) K X ⊆ below R F X ∪ below U G X := by
      intro i m
      obtain ⟨a,b⟩ := mem_below.mp m
      rcases mem_un.mp a with a|a
      · rw [left i a] at b; exact Or.inl ⟨a,b⟩
      · rw [right i a] at b; exact Or.inr ⟨a,b⟩
    have a := va.share X
    have b := pr.share X
    rw [private_loss M dj X] at a
    rw [private_loss M dj.sym X,un_comm B A] at b
    have v := loss_add M (A ∪ B) (show Disj (A ∩ X) (B ∩ X) by sets)
    have z := loss_mono M (A ∪ B) (show (A ∩ X) ∪ (B ∩ X) ⊆ X by sets)
    have := n_un (below R F X) (below U G X)
    have := n_mono inc
    omega
  have comp := partial_complete M (A ∪ B) sub l shr h
  rw [rows.add,va.size,pr.size,con_r,con_r,un_comm B A] at comp
  exact comp.mono (by unfold connect; omega)

end Depth.Oracle
