import Binary57.SixSectionGram
import Binary57.EllipticSixGraph
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57}

def slicePair (c d:C) (one:dot c.val d.val=1):Symplectic.PairData (Marks.polarMap C):=
  ⟨c,d,(dot_comm _ _).trans one⟩
abbrev Slice (c d:C) (one:dot c.val d.val=1):=(slicePair c d one).proj.ker

theorem slice_mem {c d:C} {one:dot c.val d.val=1} {x:C} :
    x∈Slice c d one ↔ dot x.val c.val=0 ∧ dot x.val d.val=0:=by
  change (dot x.val d.val,dot x.val c.val)=((0:F),(0:F)) ↔ _
  exact (by decide : ∀ a b:F,(a,b)=(0,0) ↔ b=0 ∧ a=0) _ _

private theorem two_dims (V:Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Module.finrank F ((F×F)×V)=2+Module.finrank F V:=by
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]

theorem slice_gram (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (c d:C) (one:dot c.val d.val=1) (u v:Slice c d one) :
    (∑ x:Slice c d one,heightParity x.val.val*dot x.val.val u.val.val*dot x.val.val v.val.val)=dot u.val.val v.val.val:=by
  let B:=Marks.polarMap C; let p:=slicePair c d one; let S:=Slice c d one
  have alt (x:C):B x x=0:=alternating ev x
  have sym (x y:C):B x y=B y x:=dot_comm _ _
  have inj:Function.Injective B:=LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have size:Module.finrank F S=6:=by
    have e:=(p.split alt sym).finrank_eq
    change Module.finrank F ((F×F)×S)=rank C at e
    have t:Module.finrank F ((F×F)×S)=2+Module.finrank F S:=two_dims (↥S)
    have q:=t.symm.trans e; omega
  let R:=restrictPair B S
  obtain ⟨j,stand⟩:=standard_exists 3 S R (fun x=>alt x.val) (fun x y=>sym _ _) (p.nondegenerate alt sym inj) size
  let T:=C.subtype.comp (S.subtype.comp j.toLinearMap)
  let A:DualPair V6:=j.toLinearMap.dualMap.comp (R.comp j.toLinearMap)
  have mat (x y:V6):dot (T x) (T y)=A x y:=dot_comm _ _
  have std (x y:V6):A x y=stdPair 3 0 x y:=stand x y
  have gram:=six_gram_isometry T (fun x=>ev (j x).val) A std mat
  obtain ⟨a,rfl⟩:=j.surjective u; obtain ⟨b,rfl⟩:=j.surjective v
  have act:=congrArg (fun M:DualPair V6=>M a b) gram
  change weightedPair A (fModel T) a b=A a b at act
  rw [weighted_apply] at act
  rw [←j.toEquiv.sum_comp (fun x:S=>heightParity x.val.val*dot x.val.val (j a).val.val*dot x.val.val (j b).val.val)]
  have vrow (x:V6):heightParity (j x).val.val*dot (j x).val.val (j a).val.val*dot (j x).val.val (j b).val.val=
      fModel T x*A x a*A x b:=by rw [←mat,←mat]; rfl
  exact (Finset.sum_congr rfl (fun x _=>vrow x)).trans (act.trans (mat a b).symm)

def sliceProject (c d:C) (one:dot c.val d.val=1) (ev:∀ x:C,2∣wt x.val) (u:C) (cu:dot u.val c.val=0):Slice c d one:=
  ⟨u+(dot u.val d.val) • c, slice_mem.mpr (by
    change _ ∧ _
    rcases Binary60.Low.bitCases (dot u.val d.val) with z|z
    · simp only [z,zero_smul,add_zero,cu,and_self]
    · simp only [z,one_smul,Submodule.coe_add,dot_add_left,cu,alternating ev c,z,one]; decide)⟩

theorem slice_character (c d:C) (one:dot c.val d.val=1) (ev:∀ x:C,2∣wt x.val) (u:C) (cu:dot u.val c.val=0)
    (x:Slice c d one):dot x.val.val (sliceProject c d one ev u cu).val.val=dot x.val.val u.val:=by
  change dot x.val.val (u+dot u.val d.val • c).val=_
  have ox:=(slice_mem.mp x.property).1
  rcases Binary60.Low.bitCases (dot u.val d.val) with z|z <;> simp only [z,zero_smul,one_smul,add_zero,Submodule.coe_add,dot_add_right,ox]

theorem slice_extended (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (c d:C) (one:dot c.val d.val=1) (u v:C) (cu:dot u.val c.val=0) (cv:dot v.val c.val=0):
    (∑ x:Slice c d one,heightParity x.val.val*dot x.val.val u.val*dot x.val.val v.val)=dot u.val v.val:=by
  have eq:=slice_gram hk ev hr c d one (sliceProject c d one ev u cu) (sliceProject c d one ev v cv)
  simp only [slice_character] at eq; rw [eq]
  change dot (u+dot u.val d.val • c).val v.val=dot u.val v.val
  rcases Binary60.Low.bitCases (dot u.val d.val) with z|z <;> simp only [z,zero_smul,one_smul,add_zero,Submodule.coe_add,dot_add_left,(dot_comm c.val v.val).trans cv]
end Binary57.Marks
