import Binary57.ExceptionNeighbor
namespace Binary57.Marks.ExceptionPlane
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

 
theorem affine_four_sum {G:Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    [Fintype G] [DecidableEq G] (dim:Module.finrank F G≤3) (l:G→ₗ[F] F)
    (a b c d:G) (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d)
    (aa:l a=1) (bb:l b=1) (cc:l c=1) (dd:l d=1) : a+b+c+d=0 := by
  classical
  have tw (x:G):x+x=0:=by
    calc x+x=(1:F) • x+1 • x:=by simp
         _=((1:F)+1) • x:=(add_smul _ _ _).symm
         _=0:=by rw [show (1:F)+1=0 by decide,zero_smul]
  have cancel (x y:G) (h:x+y=0):x=y:=by
    apply add_right_cancel (b:=y); rw [h,tw]
  have nz:l≠0:=by intro z; rw [z] at aa; exact zero_ne_one aa
  have f:=Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have r:Module.finrank F l.ker≤2:=by omega
  have cap:Fintype.card l.ker≤4:=by
    rw [Module.card_eq_pow_finrank (K:=F),show Fintype.card F=2 by decide]
    exact (Nat.pow_le_pow_right (by decide) r)
  let X:G→G:=fun y=>a+y
  have inj:Function.Injective X:=fun _ _ h=>add_left_cancel h
  have m (y:G) (h:l y=1):X y∈l.ker:=by change l (a+y)=0; rw [map_add,aa,h]; decide
  let xa:l.ker:=⟨X a,m a aa⟩
  let xb:l.ker:=⟨X b,m b bb⟩
  let xc:l.ker:=⟨X c,m c cc⟩
  let xd:l.ker:=⟨X d,m d dd⟩
  let y:l.ker:=⟨b+c,by change l (b+c)=0; rw [map_add,bb,cc]; decide⟩
  have ne {s t:l.ker} {u v:G} (su:s.val=X u) (tv:t.val=X v) (uv:u≠v):s≠t:=fun h=>uv (inj (su.symm.trans ((congrArg Subtype.val h).trans tv)))
  let S:Finset l.ker:={xa,xb,xc,xd}
  have four:S.card=4:=by
    simp [S,ne (s:=xa) (t:=xb) rfl rfl ab,ne (s:=xa) (t:=xc) rfl rfl ac,ne (s:=xa) (t:=xd) rfl rfl ad,
      ne (s:=xb) (t:=xc) rfl rfl bc,ne (s:=xb) (t:=xd) rfl rfl bd,ne (s:=xc) (t:=xd) rfl rfl cd]
  have all:S=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [four] using cap)
  have mem:y∈S:=by rw [all]; exact Finset.mem_univ _
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with h|h|h|h
  · have h':b+c=a+a:=congrArg Subtype.val h; rw [tw] at h'; exact False.elim (bc (cancel _ _ h'))
  · have h':b+c=a+b:=congrArg Subtype.val h; rw [add_comm a b] at h'; exact False.elim (ac (add_left_cancel h').symm)
  · have h':b+c=a+c:=congrArg Subtype.val h; exact False.elim (ab (add_right_cancel h').symm)
  · have h':b+c=a+d:=congrArg Subtype.val h
    calc a+b+c+d=(b+c)+(a+d):=by abel
         _=0:=by rw [h',tw]

theorem affine_four_submodule {G:Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    [Fintype G] (K:Submodule F G) (dim:Module.finrank F K≤3) (l:K→ₗ[F] F)
    (a b c d:K) (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d)
    (aa:l a=1) (bb:l b=1) (cc:l c=1) (dd:l d=1) : a+b+c+d=0 := by
  classical
  exact affine_four_sum dim l a b c d ab ac ad bc bd cd aa bb cc dd

variable {C:BinaryCode 57} (A:ExceptionPlane C)
theorem kernel_cases (hd:HasMinDistanceAtLeast C 26) (x:A.H) (z:A.imageWord x=0) : x=0 ∨ x=A.cH := by
  have hz:x∈A.pr.ker:=congrArg (fun y:A.E=>y.val) z
  rw [A.residual_kernel hd,Submodule.mem_span_singleton] at hz
  obtain ⟨b,rfl⟩:=hz
  rcases Binary60.Low.bitCases b with rfl|rfl <;> simp

theorem distinct_images (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (u v:A.H) (gu:A.inc u∈goods C) (gv:A.inc v∈goods C) (uv:u≠v) : A.imageWord u≠A.imageWord v := by
  intro eq
  have zero:A.imageWord (u+v)=0:=by rw [map_add,eq]; apply Subtype.ext; funext i; exact (by decide : ∀ b:F,b+b=0) _
  rcases A.kernel_cases hd _ zero with z|z
  · apply uv; apply Subtype.ext; funext i
    exact (by decide : ∀ a b:F,a+b=0→a=b) _ _ (congrArg (fun x:A.H=>x.val i) z)
  · have eqv:u+A.cH=v:=by
      have t:u+u=0:=by apply Subtype.ext; funext i; exact (by decide : ∀ b:F,b+b=0) _
      rw [←z,←add_assoc,t,zero_add]
    have bit:=halfBit_add (C:=A.H) (fun y=>ev (A.inc y)) u A.cH
    rw [eqv,A.selfRad u,add_zero,show halfBit A.cH.val=1 from A.q_c,
      show halfBit u.val=1 from (in_goods gu).1,show halfBit v.val=1 from (in_goods gv).1] at bit
    exact (by decide : ¬(1:F)=1+1) bit
end Binary57.Marks.ExceptionPlane
