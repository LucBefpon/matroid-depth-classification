/-
The restoration theorem. Once the required path is found, the single
graft lemma applies. The set of already restored components is arbitrary.
-/
import Excess
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C : α → S α} {r : Nat}

theorem need_length (fit : n P = 0 → h ≤ t)
    (chain : ∀ i, i ∈ P → ∀ j, j ∈ P → F i ⊆ F j ∨ F j ⊆ F i)
    (rows : P ⊆ R)
    (room : ∀ w, w ∈ P → h ≤ t - n (above R F (F w))) :
    n P + h ≤ t := by
  by_cases ne : P = ∅
  · have := fit (by rw [ne,n_zero])
    rw [ne,n_zero]
    omega
  obtain ⟨x,hx⟩ := nonempty.mp ne
  obtain ⟨w,m,l⟩ := minimize P (fun i => n (F i)) 0 (fun _ _ => n_nonneg _) x hx
  have s : P ⊆ above R F (F w) := by
    intro i p
    refine ⟨rows p,?_⟩
    rcases chain w m i p with a|a
    · exact a
    · rw [eq_of_card a (l i p)]; exact sub_refl _
  have := n_mono s
  have := room w m
  omega

theorem Parts.survivors (fam : Parts M E B I C) (a : J ⊆ I)
    (base : B ⊆ D) (sub : D ⊆ E) (inc : ∀ j, j ∈ J → C j ⊆ D) :
    Parts M D B J C := by
  refine ⟨base,?_,(fam.sub a).dis⟩
  intro j p
  have c := fam.comp j (a p)
  exact ⟨⟨by have := inc j p; have := c.1.1; sets,
    c.1.2.sub (sub_refl _) (by sets)⟩,c.2⟩

/-- The tree may use a different rank on the surviving labels.
Only the private components and their depth lower bounds enter
the exception estimates. All attachment tests use the old matroid. -/
theorem Parts.required_chain (fam : Parts M E B I C) (a : X ⊆ I) (b : J ⊆ X)
    (robust : Robust (excess M B C) I X J r) (rounds : t < (r : Int))
    (omitted : i ∈ X \ J) (base : B ⊆ D) (sub : D ⊆ E \ C i)
    (inc : ∀ j, j ∈ J → C j ⊆ D)
    (proxy : Parts N D B J C) (va : Valid N D R F) (sh : Short D R F t) :
    ∀ v, v ∈ Need M D (C i) R F → ∀ w, w ∈ Need M D (C i) R F →
      F v ⊆ F w ∨ F w ⊆ F v := by
  intro v hv w hw
  by_cases hit : Hit (F v) (F w)
  · exact va.lam hv.1 hw.1 hit
  obtain ⟨P,p,ip,meetP⟩ := fam.need_flat (sub_trans b a) (a omitted.1) omitted.2 base sub inc hv
  obtain ⟨Q,q,iq,meetQ⟩ := fam.need_flat (sub_trans b a) (a omitted.1) omitted.2 base sub inc hw
  have many := robust i omitted P Q p q (by sets)
  have few : n (J \ (P ∪ Q)) ≤ t := by
    apply proxy.crossing (sub_sd J (P ∪ Q)) base
        (sub_refl _) (fun j m => inc j m.1) va sh hv.1
    · exact fun j m => meetP j m.1 (fun u => m.2 (Or.inl u))
    · intro j m u
      obtain ⟨x,c,f⟩ := meetQ j m.1 (fun z => m.2 (Or.inr z))
      exact hit ⟨x,u c,f⟩
  omega

theorem Parts.required_room (fam : Parts M E B I C) (a : X ⊆ I) (b : J ⊆ X)
    (robust : Robust (excess M B C) I X J r) (rounds : t < (r : Int))
    (omitted : i ∈ X \ J) (base : B ⊆ D) (sub : D ⊆ E \ C i)
    (inc : ∀ j, j ∈ J → C j ⊆ D)
    (ht : ∀ j, j ∈ J → ∀ z, HasTree (N ／ B) (C j) z → h ≤ z)
    (proxy : Parts N D B J C) (va : Valid N D R F) (sh : Short D R F t) :
    ∀ w, w ∈ Need M D (C i) R F → h ≤ t - n (above R F (F w)) := by
  intro w hw
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨P,p,ip,meetP⟩ := fam.need_flat (sub_trans b a) (a omitted.1) omitted.2 base sub inc hw
  have many := robust i omitted P P p p (by sets)
  have few : n (J \ (P ∪ P)) ≤ t := by
    apply proxy.too_deep (sub_sd J (P ∪ P)) base
        (sub_refl _) (fun j m => inc j m.1) va sh hw.1
        (fun j m => ht j m.1) bad
    exact fun j m => meetP j m.1 (fun u => m.2 (Or.inl u))
  omega

theorem Parts.restore_one (fam : Parts M E B I C) (a : X ⊆ I) (b : J ⊆ X)
    (robust : Robust (excess M B C) I X J r) (rounds : t < (r : Int))
    (nonempty : J ≠ ∅) (omitted : i ∈ X \ J) (base : B ⊆ D) (sub : D ⊆ E \ C i)
    (inc : ∀ j, j ∈ J → C j ⊆ D)
    (ht : HasTree (M ／ B) (C i) h ∧ ∀ j, j ∈ J → ∀ z, HasTree (M ／ B) (C j) z → h ≤ z) :
    Lifts M D (D ∪ C i) t := by
  refine ⟨sub_left _ _,?_⟩
  rintro R F ⟨rows,va,sh,f⟩
  have tr : HasTree M D t := ⟨R,F,va,sh⟩
  obtain ⟨j,m⟩ := Depth.nonempty.mp nonempty
  have u := (fam.comp j (a (b m))).1.1
  have fit := ht.2 j m _ ((tr.contract base).restrict (show C j ⊆ D \ B by
    have := inc j m; sets))
  have pr : HasTree (M ／ D) (C i) h := by
    obtain ⟨P,G,v,s⟩ := ht.1
    exact ⟨P,G,v.eqOn (fam.private_eq (a omitted.1) base sub).symm,s⟩
  have proxy := fam.survivors (sub_trans b a) base (sub_trans sub (sub_sd _ _)) inc
  have chain := fam.required_chain a b robust rounds omitted base sub inc proxy va sh
  have room := fam.required_room a b robust rounds omitted base sub inc ht.2 proxy va sh
  have space := need_length (fun _ => fit) chain (fun _ m => m.1) room
  exact attach (by sets) rows va sh f pr chain space

end Depth.Oracle
