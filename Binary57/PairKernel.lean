import Binary57.SymplecticSplit
namespace Binary57.Symplectic
open BinaryBasics CodeArithmetic
variable {V:Type*} [AddCommGroup V] [Module F V] {B:DualPair V}
theorem PairData.kernel_perp (p:PairData B) (u:p.proj.ker) : B p.a u.val=0 := by
  have h:(B p.b u.val,B p.a u.val)=(0,0):=u.property
  exact congrArg (fun v:F×F => v.2) h
end Binary57.Symplectic
