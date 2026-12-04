import Binary57.ExceptionPlane
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C : BinaryCode 57} (A : ExceptionPlane C)

theorem outside_full (i:Fin 57) (z:A.c.val i=0) (o:A.e.val i=0) : i=A.p := by
  apply single_zero A.ew A.dw A.cw A.sum A.ep A.dp i o
  have h:=congrArg (fun y:C=>y.val i) A.sum
  change A.e.val i + A.d.val i=A.c.val i at h
  simpa [o,z] using h

theorem high_rad (par:∀ y:A.E,2∣wt y.val) : A.imageWord A.eH ∈ radical A.E := by
  intro y
  obtain ⟨x,hx⟩:=y.property
  change dot y.val (A.pr A.eH)=0
  rw [←hx]
  have row (i:Fin 57) : A.pr x i * A.pr A.eH i = A.pr x i := by
    change (if A.c.val i=0 then x.val i else 0)*(if A.c.val i=0 then A.e.val i else 0)=(if A.c.val i=0 then x.val i else 0)
    by_cases z:A.c.val i=0
    · rcases Binary60.Low.bitCases (A.e.val i) with o|o
      · obtain rfl:=A.outside_full i z o
        rw [if_pos A.cp,if_pos A.cp,(hyper_member.mp x.property).2,zero_mul]
      · rw [if_pos z,if_pos z,o,mul_one]
    · rw [if_neg z,if_neg z,zero_mul]
  change (∑ i, A.pr x i * A.pr A.eH i)=0
  simp_rw [row]
  have cast:= (ZMod.natCast_eq_zero_iff (wt (A.pr x)) 2).mpr (par (A.imageWord x))
  change ((hammingNorm (A.pr x):ℕ):F)=0 at cast
  rw [norm_eq_sum,Nat.cast_sum] at cast
  simpa only [ZMod.natCast_zmod_val] using cast

theorem parity_pair (ev : ∀ x:C,2∣wt x.val) (par:∀ y:A.E,2∣wt y.val) (x:A.H) :
    heightParity x.val + heightParity (x+A.cH).val = 1 + halfBit (A.imageWord x).val := by
  have evH (y:A.H) : 2∣wt y.val := ev (A.inc y)
  have bit:=halfBit_add evH x A.cH
  rw [A.selfRad x,add_zero,show halfBit A.cH.val=1 from A.q_c] at bit
  have complement : (halfBit x.val).val + (halfBit (x+A.cH).val).val = 1 := by
    rw [bit]; exact (by decide : ∀ a:F,a.val+(a+1).val=1) _
  have h:=four_height (evH x)
  have t:=four_height (evH (x+A.cH))
  have pair:=projected_pair A.cH x
  change wt x.val + wt (x+A.cH).val=wt A.c.val+2*wt (A.imageWord x).val at pair
  rw [A.cw] at pair
  have even:=par (A.imageWord x)
  change 4*height x.val=(wt x.val:ℤ)-28+2*(halfBit x.val).val at h
  change 4*height (x+A.cH).val=(wt (x+A.cH).val:ℤ)-28+2*(halfBit (x+A.cH).val).val at t
  have sum : height x.val+height (x+A.cH).val = ((wt (A.imageWord x).val/2:ℕ):ℤ)-7 := by omega
  have cast:=congrArg (fun z:ℤ=>(z:F)) sum
  change (height x.val:F)+(height (x+A.cH).val:F)=1+((wt (A.imageWord x).val/2:ℕ):F)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at cast
  rw [cast]
  exact (by decide : ∀ u:F,u-7=1+u) _

theorem neighbor_line (hr:Module.finrank F (radical C)=0) (v:A.H) (good:A.inc v∈goods C) : dot v.val A.e.val=1 := by
  obtain ⟨_,i,rep,g⟩:=in_goods good
  have ci:A.c.val i=0 := ((rep A.c).symm.trans (dot_comm _ _)).trans
    ((A.represents (A.inc v)).trans (hyper_member.mp v.property).2)
  have ne:i≠A.p := by
    intro eq
    have same (x:C) : dot x.val (A.inc v).val=dot x.val A.c.val := by rw [rep,A.represents,eq]
    have rad:(A.inc v)+A.c∈radical C := by
      intro x; rw [Submodule.coe_add,dot_add_right,same]
      exact (by decide : ∀ z:F,z+z=0) _
    have bot : radical C=⊥ := Submodule.finrank_eq_zero.mp hr
    rw [bot,Submodule.mem_bot] at rad
    have eqv : (A.inc v)=A.c := by
      apply Subtype.ext; funext j
      have u:=congrArg (fun x:C=>x.val j) rad
      exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ u
    rw [eqv] at g
    rcases g.1 with w|w <;> have t:=A.cw <;> omega
  have one : A.e.val i=1 := (Binary60.Low.bitCases _).resolve_left (fun o=>ne (A.outside_full i ci o))
  exact (dot_comm _ _).trans ((rep A.e).trans one)

theorem neighbor_hull (ev:∀ x:C,2∣wt x.val) (par:∀ y:A.E,2∣wt y.val)
    (v:A.H) (good:A.inc v∈goods C) (one:dot v.val A.e.val=1) :
    halfBit (A.imageWord v).val=0 ∧ A.imageWord v∈radical A.E := by
  obtain ⟨_,i,rep,g⟩:=in_goods good
  have ci:A.c.val i=0 := ((rep A.c).symm.trans (dot_comm _ _)).trans
    ((A.represents (A.inc v)).trans (hyper_member.mp v.property).2)
  have period (x:A.H) (zero:dot x.val v.val=0) :
      halfBit (A.imageWord (x+v)).val=halfBit (A.imageWord x).val := by
    have ix:x.val i=0 := ((rep (A.inc x)).symm.trans zero)
    have xc:(A.inc (x+A.cH)).val i=0 := by change x.val i+A.c.val i=0; rw [ix,ci,add_zero]
    have a:=A.parity_pair ev par (x+v)
    have b:=A.parity_pair ev par x
    have t:=g.2 (A.inc x) ix
    have u:=g.2 (A.inc (x+A.cH)) xc
    change heightParity (x+v).val=heightParity x.val at t
    change heightParity (x+A.cH+v).val=heightParity (x+A.cH).val at u
    rw [add_right_comm x v A.cH,t,u,b] at a
    exact (add_left_cancel a).symm
  have v0 : halfBit (A.imageWord v).val=0 := by
    have z:=period 0 (by simp [dot]); simpa [halfBit] using z
  have kernel (x:A.H) (z:dot x.val v.val=0) : dot (A.imageWord x).val (A.imageWord v).val=0 := by
    have h:=period x z; rw [map_add,halfBit_add par,v0,add_zero] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  refine ⟨v0,?_⟩
  rintro ⟨_,x,rfl⟩
  change dot (A.imageWord x).val (A.imageWord v).val=0
  rcases Binary60.Low.bitCases (dot x.val v.val) with z|z
  · exact kernel x z
  · have ez:dot A.eH.val v.val=1 := (dot_comm _ _).trans one
    have u:=kernel (x+A.eH) (by rw [Submodule.coe_add,dot_add_left,z,ez]; decide)
    have re:=A.high_rad par (A.imageWord v)
    rw [map_add,Submodule.coe_add,dot_add_left,dot_comm (A.imageWord A.eH).val,re,add_zero] at u
    exact u
end Binary57.Marks.ExceptionPlane
