import Binary57.GoodFunctional
import Binary57.SevenObstructions
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
variable {C:BinaryCode 57}

def GoodWord (c:C) : Prop := halfBit c.val=1 ∧ ∃ p:Fin 57,(∀ x:C,dot x.val c.val=x.val p) ∧ Good p c
noncomputable def goods (C:BinaryCode 57) : Finset C := ((nonsing C).filter (fun p => Good p (rep C p))).image (rep C)

theorem in_goods {x:C} (mem:x∈goods C) : GoodWord x := by
  obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp mem
  have z:=Finset.mem_filter.mp m; have t:=Finset.mem_filter.mp z.1
  exact ⟨t.2,p,rep_at (Finset.mem_filter.mp t.1).2,z.2⟩

theorem rep_inj {i j:Fin 57} (hi:Function.Injective (column C)) (a:marked C i) (b:marked C j)
    (e:rep C i=rep C j) : i=j := by
  apply hi; ext x; change x.val i=x.val j
  rw [←rep_at a,←rep_at b,e]

theorem good_card (hi:Function.Injective (column C)) :
    (goods C).card=((nonsing C).filter (fun p => Good p (rep C p))).card := by
  apply Finset.card_image_of_injOn
  intro i mi j mj e
  exact rep_inj hi (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp mi).1).1).2
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).1).2 e

theorem card_seven {β:Type*} [DecidableEq β] (S:Finset β) (big:7≤S.card) :
    ∃ f:Fin 7↪β,∀ i,f i∈S := by
  let e := Fintype.equivFin S
  have le : 7≤Fintype.card S := by simpa only [Fintype.card_coe] using big
  let f (i:Fin 7) : S := e.symm (Fin.castLE le i)
  exact ⟨⟨fun i => (f i).val,fun i j hij => Fin.ext (by
    have z := e.symm.injective (Subtype.ext hij : f i=f j)
    exact congrArg (fun k:Fin (Fintype.card S) => k.val) z)⟩,fun i => (f i).property⟩

theorem good_on_half (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (e:M ≃ₗ[F] C) (x:C) (h:GoodWord x) : evalHalf e ev x=1 := by
  obtain ⟨_,p,r,g⟩:=h; exact one_on_good hk ev hr e p x r g

theorem good_nonzero {x:C} (g:GoodWord x) : x≠0 := by
  rintro rfl; have q:=g.1; simp [halfBit] at q

theorem good_support {x:C} (g:GoodWord x) : heightParity x.val=1 := by
  obtain ⟨_,p,r,_,per⟩:=g
  have z:=per 0 rfl; rw [zero_add] at z
  exact z.trans (by norm_num [heightParity,height,halfBit]; decide)

theorem sum_support {x y:C} (a:GoodWord x) (b:GoodWord y) (orth:dot x.val y.val=0) :
    heightParity (x+y).val=1 := by
  obtain ⟨_,p,r,_,per⟩:=b; exact (per x ((r x).symm.trans orth)).trans (good_support a)

noncomputable def neighbors (S:Finset C) (c:C) := S.filter (fun y => y≠c ∧ dot c.val y.val=0)

end Binary57.Marks
