import Binary57.NineSupportStructure
import Binary57.JointHalfLoss
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

 

theorem two_hyperplane_constant (f:Word 6→F) (deg:degreeLE 2 f)
    (a b:Word 6→ₗ[F] F) (u v:Word 6)
    (au:a u=1) (bu:b u=0) (av:a v=0) (bv:b v=1)
    (va:∀ x,a x=0→f x=0) (vb:∀ x,b x=0→f x=0)
    (x y:Word 6) (ax:a x=1) (bx:b x=1) (ay:a y=1) (by':b y=1) :
    f x=f y := by
  let g := diff v (diff u f)
  have G (z:Word 6) (az:a z=1) (bz:b z=1):g z=f z:=by
    have u0:a (z+u)=0:=by rw [map_add,az,au]; decide
    have v0:b (z+v)=0:=by rw [map_add,bz,bv]; decide
    have uv0:a (z+v+u)=0:=by rw [map_add,map_add,az,av,au]; decide
    change f (z+v+u)-f (z+v)-(f (z+u)-f z)=_
    rw [va _ uv0,vb _ v0,va _ u0]
    abel
  have t:=deg u v (y-x) x
  have e:x+(y-x)=y:=by abel
  change g (x+(y-x))-g x=0 at t
  rw [e,G y ay by',G x ax bx] at t
  exact (sub_eq_zero.mp t).symm

variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem descends_from_two_with_zero (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (G H:GoodPoint D) (ort:D.quotientPair G.z H.z=1) (p:Word 6)
    (pa:D.quotientPair G.z p=1) (pb:D.quotientPair H.z p=1) (mass:D.layerMass p=0) :
    ∀ z u,heightParity (D.word z u).val=heightParity (D.word z 0).val := by
  intro z u
  let f := fun c:C=>heightParity c.val
  let d := fun y:Word 6=>f (D.word y u)-f (D.word y 0)
  have r (y:Word 6):d y=diff (D.rootL u) f (D.sectionL y):=by
    change f (D.word y u)-f (D.word y 0)=f (D.word y 0+D.word 0 u)-f (D.word y 0)
    have e:=D.root_add y 0 u
    rw [zero_add] at e
    rw [←e]
  have deg:degreeLE 2 d:=by
    have k:=FiveFrame.radical_difference_deg (E:=C) ev (D.root u)
    have t:=degree_precomp 2 D.sectionL.toAddMonoidHom (diff (D.rootL u) f) k
    change degreeLE 2 (fun y=>diff (D.rootL u) f (D.sectionL y)) at t
    exact (congrArg (fun f:Word 6→F=>degreeLE 2 f) (funext r)).mpr t
  have zero (P:GoodPoint D) (y:Word 6) (eq:D.quotientPair P.z y=0):d y=0:=by
    have l:=P.full_shortened hk hd ev (by omega) (Or.inr m) y u eq
    have r:=P.full_shortened hk hd ev (by omega) (Or.inr m) y 0 eq
    exact sub_eq_zero.mpr (l.trans r.symm)
  have pz:p≠0:=by intro h; rw [h,map_zero] at pa; exact zero_ne_one pa
  have off (t:Word 2):0≤D.ht p t:=height_nonneg_word hd ev _
    (fun r=>pz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp r)))
  have ht (t:Word 2):D.ht p t=0:=by
    have h:=Finset.single_le_sum (s:=Finset.univ) (fun x _=>off x) (Finset.mem_univ t)
    change D.ht p t≤D.layerMass p at h
    exact le_antisymm (h.trans_eq mass) (off t)
  have p0:d p=0:=by
    change ((D.ht p u:ℤ):F)-((D.ht p 0:ℤ):F)=0
    rw [ht,ht,Int.cast_zero,sub_self]
  apply sub_eq_zero.mp
  change d z=0
  rcases Binary60.Low.bitCases (D.quotientPair G.z z) with az|az
  · exact zero G z az
  rcases Binary60.Low.bitCases (D.quotientPair H.z z) with bz|bz
  · exact zero H z bz
  have diag (x:Word 6):D.quotientPair x x=0:=Symplectic.alternating ev (D.word x 0)
  have gp:D.quotientPair H.z G.z=1:=(dot_comm _ _).trans ort
  exact (two_hyperplane_constant d deg (D.quotientPair G.z) (D.quotientPair H.z)
    H.z G.z ort (diag _) (diag _) gp (zero G) (zero H) z p az bz pa pb).trans p0
end Binary57.Chart
