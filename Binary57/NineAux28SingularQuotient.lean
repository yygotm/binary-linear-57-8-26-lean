import Binary57.NineAux28SingularChart
namespace Binary57.Chart.NineSing28
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic SevenEval
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem overlap_five (x y:Word 5):
    wt x+wt y=wt (x+y)+2*(∑ i:Fin 5,((x i*y i).val)) := by
  unfold wt
  rw [norm_eq_sum,norm_eq_sum,norm_eq_sum,←Finset.sum_add_distrib,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=> (by decide :
    ∀ a b:F,a.val+b.val=(a+b).val+2*(a*b).val) _ _)

def axisForm (w:Word 2):Word 5 :=
  w 0 • FiveFrame.edge 0 1+w 1 • FiveFrame.edge 2 3

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 5} (H:NineSing28 D T)

 

theorem axis_relabel (unique:((Finset.univ:Finset (Word 2)).filter (fun w=>wt (H.P (0,w)).val=4)).card=1) :
    ∃ (J:Word 2≃ₗ[F] Word 2) (e:Equiv.Perm (Fin 5)),∀ w,
      (H.P (0,J w)).val=FiveFrame.rename e (axisForm w) := by
  let G (w:Word 2):ℕ:=wt (H.P (0,w)).val
  have z:G 0=0:=by
    change wt (H.P (0,0)).val=0
    rw [show ((0:Word 2),(0:Word 2))=0 from rfl,map_zero,Submodule.coe_zero]; decide
  have shape (w:Word 2) (n:w≠0):G w=2 ∨ G w=4:=by
    have b:2∣G w:=(NineQuotient28.mem_evenFive _).mp (H.P (0,w)).property
    have cap:G w≤5:=(Finset.card_filter_le _ _).trans (by decide)
    have p:0<G w:=by
      by_contra! eq
      have w0:G w=0:=by omega
      have v:(H.P (0,w)).val=0:=hammingNorm_eq_zero.mp w0
      have f:((0:Word 2),w)=0:=H.P.map_eq_zero_iff.mp (Subtype.ext v)
      exact n (congrArg Prod.snd f)
    omega
  let S:=Finset.univ.filter (fun w:Word 2=>G w=4)
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp unique
  have high:G a=4:=by
    have t:a∈S:=by unfold S G; rw [ha]; simp
    exact (Finset.mem_filter.mp t).2
  have na:a≠0:=by intro eq; rw [eq,z] at high; omega
  obtain ⟨b,nb,ba⟩:= (by decide : ∀ a:Word 2,a≠0→∃ b:Word 2,b≠0 ∧ b≠a) a na
  let c:=a+b
  have cn:c≠0:=fun e=>ba ((add_eq_zero_iff_eq _ _).mp e).symm
  have ca:c≠a:=fun e=>nb (add_left_cancel (e.trans (add_zero a).symm))
  have bc:b≠c:=by
    intro e
    have s:a+b=0+b:=e.symm.trans (zero_add b).symm
    exact na (add_right_cancel s)
  have below (w:Word 2) (nw:w≠0) (wa:w≠a):G w=2:=by
    apply (shape w nw).resolve_right
    intro k
    have u:w∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩
    unfold S G at u
    rw [ha,Finset.mem_singleton] at u
    exact wa u
  let x:Word 5:=(H.P (0,b)).val
  let y:Word 5:=(H.P (0,c)).val
  have xb:wt x=2:=below b nb ba
  have yb:wt y=2:=below c cn ca
  have together:b+c=a:=by
    funext i
    exact (by decide : ∀ a b:F,b+(a+b)=a) _ _
  have xy:x+y=(H.P (0,a)).val:=by
    change (H.P (0,b)+(H.P (0,c))).val=_
    rw [←map_add,Prod.mk_add_mk,zero_add,together]
  have mass:=overlap_five x y
  rw [xb,yb,xy,show wt (H.P (0,a)).val=4 from high] at mass
  have dis (i:Fin 5):x i*y i=0:=by
    have le:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:Fin 5=>(x j*y j).val)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    apply (ZMod.val_injective 2)
    simp only [ZMod.val_zero]
    omega
  obtain ⟨e,ex,ey⟩:=disjoint_pair_relabel x y xb yb dis
  let A:=pairSpan b c
  have inj:Function.Injective A:=pairSpan_injective b c nb cn bc
  let J:=LinearEquiv.ofBijective A ⟨inj,Finite.surjective_of_injective inj⟩
  have X:x=FiveFrame.rename e (FiveFrame.edge 0 1):=by
    funext i
    obtain ⟨k,rfl⟩:=e.surjective i
    rw [ex,FiveFrame.rename_eval,e.symm_apply_apply]
    exact (by decide : ∀ i:Fin 5,(if i.val<2 then (1:F) else 0)=FiveFrame.edge 0 1 i) _
  have Y:y=FiveFrame.rename e (FiveFrame.edge 2 3):=by
    funext i
    obtain ⟨k,rfl⟩:=e.surjective i
    rw [ey,FiveFrame.rename_eval,e.symm_apply_apply]
    exact (by decide : ∀ i:Fin 5,(if (2:ℕ) ≤ i.val ∧ i.val<4 then (1:F) else 0)=FiveFrame.edge 2 3 i) _
  refine ⟨J,e,fun w=>?_⟩
  change (H.P (0,w 0 • b+w 1 • c)).val=_
  rw [show ((0:Word 2),w 0 • b+w 1 • c)=w 0 • ((0:Word 2),b)+w 1 • ((0:Word 2),c) by simp,
    map_add,map_smul,map_smul,axisForm,map_add,map_smul,map_smul]
  change w 0 • x+w 1 • y=_
  rw [X,Y]

end Binary57.Chart.NineSing28
