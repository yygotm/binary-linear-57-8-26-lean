import Binary57.FrameComplement
namespace Binary57.Marks.StarFrame
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
variable {C:BinaryCode 57} {A:StarFrame C}

structure Axes (A:StarFrame C) where
  e:Word 4 ≃ₗ[F] A.W
  q:∀ x,halfBit (e x).val.val=anisPair x
namespace Axes
variable (J:Axes A)
def t (c:C):Word 4:=J.e.symm ⟨A.tail c,(A.mem_W _).mpr (A.tail_perp c)⟩
theorem t_spec (c:C):(J.e (J.t c)).val=A.tail c:=congrArg Subtype.val (J.e.apply_symm_apply _)
theorem recover (c:C):A.U (A.projection c)+(J.e (J.t c)).val=c:=by rw [J.t_spec,A.packed]
theorem t_zero (c:C):J.t c=0 ↔ A.tail c=0:=by
  constructor
  · intro z; rw [←J.t_spec c,z,map_zero]; rfl
  · intro z; apply J.e.injective; apply Subtype.ext; rw [J.t_spec,z,map_zero]; rfl

theorem polar (ev:∀ x:C,2∣wt x.val) (x y:Word 4):dot (J.e x).val.val (J.e y).val.val=stdPair 2 0 x y:=by
  have e:=J.q (x+y); rw [map_add] at e
  change halfBit ((J.e x).val+(J.e y).val).val=_ at e
  rw [halfBit_add ev,J.q,J.q,anis_add_public] at e
  exact add_left_cancel e

theorem t_pair (ev:∀ x:C,2∣wt x.val) (c d:C):dot (A.tail c).val (A.tail d).val=stdPair 2 0 (J.t c) (J.t d):=by
  rw [←J.t_spec c,←J.t_spec d]; exact J.polar ev _ _

theorem full_pair (ev:∀ x:C,2∣wt x.val) (c d:C):
    dot c.val d.val=modelPair (A.projection c) (A.projection d)+stdPair 2 0 (J.t c) (J.t d):=by
  conv_lhs => rw [←A.packed c,←A.packed d]
  simp only [Submodule.coe_add,dot_add_left,dot_add_right,A.U_pair,J.t_pair ev,A.complement_dot _ (A.tail_perp c),
    show dot (A.U (A.projection c)).val (A.tail d).val=0 from (dot_comm _ _).trans (A.complement_dot _ (A.tail_perp d) _),zero_add,add_zero]

theorem good_q (ev:∀ x:C,2∣wt x.val) (c:C) (g:GoodWord c):Q4 (A.projection c)+anisPair (J.t c)=1:=by
  have z:=halfBit_add ev (A.U (A.projection c)) (A.tail c)
  rw [A.packed,g.1,A.q_in_frame ev,show dot (A.U (A.projection c)).val (A.tail c).val=0 from
    (dot_comm _ _).trans (A.complement_dot _ (A.tail_perp c) _),add_zero,←J.t_spec c,J.q] at z; exact z.symm

def axis (b:Bool) (x:Word 4):Prop:=if b then x 2=0 ∧ x 3=0 else x 0=0 ∧ x 1=0
instance (b:Bool) (x:Word 4):Decidable (axis b x):=by unfold axis; infer_instance

def side (x:Word 4):Bool:=decide (x 2=0 ∧ x 3=0)
private theorem sides:∀ x y:Word 4,anisPair x=1 → anisPair y=1 → stdPair 2 0 x y=1 → side x=side y:=by decide +kernel
private theorem on_side:∀ x:Word 4,anisPair x=1 → axis (side x) x:=by decide +kernel

 
theorem common_axis (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0):
    ∃ b:Bool,∀ c∈goods C,axis b (J.t c) ∨ (A.projection c=0 ∧ axis (!b) (J.t c)):=by
  obtain ⟨h,rep⟩:=shift_for_goods hk ev hr
  let f:=fun x:C=>heightParity (x+h).val
  have pr (c:C) (hc:c∈goods C):Preserves f c:=shifted_preserves ev (in_goods hc) (rep c hc)
  have gen:=fun i=>pr _ (A.good i)
  have inner (c:C) (gc:c∈goods C) (nz:J.t c≠0):anisPair (J.t c)=1:=by
    rw [←J.q,J.t_spec]; exact (A.mixed_restriction ev hr h gen c (in_goods gc) (pr c gc) (fun z=>nz ((J.t_zero c).mpr z))).2
  have same (c d:C) (g:c∈goods C) (l:d∈goods C) (p:A.projection c≠0) (r:A.projection d≠0)
      (w:J.t c≠0) (z:J.t d≠0):side (J.t c)=side (J.t d):=by
    by_cases eq:A.tail c=A.tail d
    · have j:J.t c=J.t d:=J.e.injective (Subtype.ext ((J.t_spec c).trans (eq.trans (J.t_spec d).symm)))
      rw [j]
    · apply sides _ _ (inner c g w) (inner d l z); rw [←J.t_pair ev]
      exact A.mixed_tails_pair ev hr h gen c d (in_goods g) (in_goods l) (pr c g) (pr d l)
        p r (fun e=>w ((J.t_zero c).mpr e)) (fun e=>z ((J.t_zero d).mpr e)) eq
  let mixed (c:C):Prop:=c∈goods C ∧ A.projection c≠0 ∧ J.t c≠0
  have pick:∃ b:Bool,∀ c,mixed c → side (J.t c)=b:=by
    by_cases ex:∃ c,mixed c
    · obtain ⟨d,gd,p,z⟩:=ex; exact ⟨side (J.t d),fun c ⟨g,r,w⟩=>same c d g gd r p w z⟩
    · exact ⟨true,fun c m=>False.elim (ex ⟨c,m⟩)⟩
  obtain ⟨b,all⟩:=pick; refine ⟨b,fun c gc=>?_⟩
  by_cases z:J.t c=0
  · left; rw [z]; exact (by decide : ∀ b:Bool,axis b 0) b
  have good:=on_side _ (inner c gc z)
  by_cases eq:side (J.t c)=b
  · exact Or.inl (eq ▸ good)
  have neq:side (J.t c)=(!b):=(by decide : ∀ a b:Bool,a≠b → a=(!b)) _ _ eq
  refine Or.inr ⟨?_,neq ▸ good⟩
  by_contra n; exact eq (all c ⟨gc,n,z⟩)
end Axes
end Binary57.Marks.StarFrame
