import Binary57.ExceptionFour
import Binary57.SixWithFrame
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} (A:ExceptionPlane C)

theorem common_excludes (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=120) (hr:Module.finrank F (radical C)=0)
    (k:(nonsing C).card=8) (x y z:C) (gx:x∈goods C) (gy:y∈goods C) (gz:z∈goods C)
    (xy:x≠y) (xz:x≠z) (yz:y≠z) (xc:dot A.c.val x.val=0) (yc:dot A.c.val y.val=0)
    (zx:dot z.val x.val=0) (zy:dot z.val y.val=0) : False := by
  rcases Binary60.Low.bitCases (dot x.val y.val) with ort|non
  · exact triangle_contra hk hd ev hi hr x y z (in_goods gx) (in_goods gy) (in_goods gz) xy xz yz ort
      ((dot_comm _ _).trans zx) ((dot_comm _ _).trans zy)
  have diff:A.c≠z:=by
    intro h; obtain ⟨_,_,_,g⟩:=in_goods gz
    have w:=A.cw; rw [h] at w; rcases g.1 with u|u <;> omega
  let f (v:C):ℤ:=if dot v.val x.val=0 ∧ dot v.val y.val=0 then L v else 0
  have lc:L A.c=2:=by
    rw [L,N,if_pos A.q_c,mark_indicator hi,if_pos (A.marked_c hr)]
    unfold height; rw [show hammingNorm A.c.val=26 from A.cw,A.q_c]; decide
  have ub: (∑ v∈({A.c,z}:Finset C),f v)≤∑ v:C,f v:=Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun v _ _=>by dsimp [f]; split <;> first | exact L_nonneg hd ev _ | rfl)
  rw [Finset.sum_pair diff,show f A.c=2 by dsimp [f]; rw [if_pos ⟨xc,yc⟩,lc],
    show f z=L z from if_pos ⟨zx,zy⟩] at ub
  change 2+L z≤crossMass L x y at ub
  rw [cross_formula hk ev hf hi br hr _ _ (in_goods gx).1 (in_goods gy).1 non,k] at ub
  have a:=good_L hi x gx; have b:=good_L hi y gy; have d:=good_L hi z gz; have t:=L_nonneg hd ev (x+y)
  omega

private theorem even_row (p:Word 4) (sum:p 0+p 1+p 2+p 3=0)
    (unique:∀ i j:Fin 4,i≠j→p i=0→p j=0→False):∀ i,p i=1 := by revert p; decide +kernel

theorem pair_in {T:Finset C} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=0) (incl:T⊆goods C) (n:3≤T.card) :
    ∃ a∈T,∃ b∈T,dot a.val b.val=1 := by
  by_contra! no
  let f:Fin 3↪T:=(Fin.castLEEmb (show 3≤Fintype.card T by simpa using n)).trans (Fintype.equivFin T).symm.toEmbedding
  let v (i:Fin 3):C:=(f i).val
  have inj:Function.Injective v:=Subtype.val_injective.comp f.inj'
  have g i:=in_goods (incl (f i).property)
  have e (i j):dot (v i).val (v j).val=0:=(Binary60.Low.bitCases _).resolve_right (no _ (f i).property _ (f j).property)
  exact triangle_contra hk hd ev hi hr (v 0) (v 1) (v 2) (g _) (g _) (g _) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (e _ _) (e _ _) (e _ _)

private theorem assemble_frame (ev:∀ x:C,2∣wt x.val) (a b c d:C)
    (ga:a∈goods C) (gb:b∈goods C) (gc:c∈goods C) (gd:d∈goods C)
    (ab:dot a.val b.val=1) (ac:dot a.val c.val=1) (ad:dot a.val d.val=1)
    (bc:dot b.val c.val=1) (bd:dot b.val d.val=1) (cd:dot c.val d.val=1) :
    Nonempty (StarFrame C) := by
  have ba:dot b.val a.val=1:=(dot_comm _ _).trans ab
  have ca:dot c.val a.val=1:=(dot_comm _ _).trans ac
  have da:dot d.val a.val=1:=(dot_comm _ _).trans ad
  have cb:dot c.val b.val=1:=(dot_comm _ _).trans bc
  have db:dot d.val b.val=1:=(dot_comm _ _).trans bd
  have dc:dot d.val c.val=1:=(dot_comm _ _).trans cd
  refine ⟨⟨![a,b,c,d],?_,?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · intro i j
    by_cases eq:i=j
    · subst j; rw [if_pos rfl]; exact Symplectic.alternating ev _
    rw [if_neg eq]
    fin_cases i <;> fin_cases j
    · exact (eq rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact ba
    · exact (eq rfl).elim
    · exact bc
    · exact bd
    · exact ca
    · exact cb
    · exact (eq rfl).elim
    · exact cd
    · exact da
    · exact db
    · exact dc
    · exact (eq rfl).elim

include A in
theorem gives_frame (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : Nonempty (StarFrame C) := by
  obtain ⟨k,g7⟩:=elliptic_seven_good hk hd ev hf hi br hr top
  obtain ⟨v,inj,good⟩:=A.four_lifts hk hd ev hf hi br hr k top
  let w (i:Fin 4):C:=A.inc (v i)
  have wi:Function.Injective w:=fun i j eq=>inj (Subtype.ext (congrArg (fun z:C=>z.val) eq))
  let S:=Finset.univ.image w
  let T:=goods C \ S
  have four:S.card=4:=by simp [S,Finset.card_image_of_injective _ wi]
  have sub:S⊆goods C:=by intro x hx; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx; exact good i
  have other:T.card=3:=by rw [Finset.card_sdiff_of_subset sub,g7,four]
  have allT:T⊆goods C:=Finset.sdiff_subset
  have separate (z:C) (mz:z∈T) (i:Fin 4): w i≠z := by
    intro h; exact (Finset.mem_sdiff.mp mz).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have cross (z:C) (mz:z∈T) : ∀ i,dot z.val (w i).val=1 := by
    let p:Word 4:=fun i=>dot z.val (w i).val
    let b : A.H →ₗ[F] F := (Binary60.dotLin z.val).comp A.H.subtype
    have val (i:Fin 4):b (v i)=p i:=dot_comm _ _
    have lin := congrArg (fun y:A.H=>b y) (A.lift_sum hk hd ev hf hi hr v inj good)
    change b (v 0+v 1+v 2+v 3)=b 0 at lin
    rw [map_add,map_add,map_add,map_zero,val 0,val 1,val 2,val 3] at lin
    have sum:p 0+p 1+p 2+p 3=0:=lin
    apply even_row p sum
    intro i j ne xi yj
    have ort (l:Fin 4):dot A.c.val (w l).val=0:=((dot_comm _ _).trans (A.represents _)).trans (hyper_member.mp (v l).property).2
    exact A.common_excludes hk hd ev hf hi br hr k _ _ _ (good i) (good j) (allT mz) (wi.ne ne)
      (separate _ mz _) (separate _ mz _) (ort _) (ort _) xi yj
  obtain ⟨a,ma,b,mb,ab⟩:=pair_in hk hd ev hi hr sub (by omega)
  obtain ⟨c,mc,d,md,cd⟩:=pair_in hk hd ev hi hr allT (by omega)
  have join (x:C) (mx:x∈T) (y:C) (my:y∈S):dot x.val y.val=1:=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp my; exact cross _ mx i
  have ca:=join _ mc _ ma; have cb:=join _ mc _ mb; have da:=join _ md _ ma; have db:=join _ md _ mb
  exact assemble_frame ev a b c d (sub ma) (sub mb) (allT mc) (allT md)
    ab ((dot_comm _ _).trans ca) ((dot_comm _ _).trans da)
    ((dot_comm _ _).trans cb) ((dot_comm _ _).trans db) cd

end Binary57.Marks.ExceptionPlane

namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
theorem no120 {C:BinaryCode 57} (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=120) (hr:Module.finrank F (radical C)=0)
    (top:∀ x:C,wt x.val≤44) : False := by
  obtain ⟨A⟩:=elliptic_exception_plane hk hd ev hf hi br hr top
  obtain ⟨J⟩:=A.gives_frame hk hd ev hf hi br hr top
  obtain ⟨k,g7⟩:=elliptic_seven_good hk hd ev hf hi br hr top
  have cap:=J.six_with_frame hk hd ev hf hi br hr k; omega
end Binary57.Marks
