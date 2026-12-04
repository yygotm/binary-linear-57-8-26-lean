import Binary57.HeavyModel
import Binary57.SectionCount
import Binary57.PfaffianMask
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Cost.Aligned
variable {C : BinaryCode 57} {c : C} {i : Fin 9} (A : Aligned c i)

include A in
theorem impossible (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C))
    (cases : AfterBalanced (delta C) (Module.finrank F (radical C))) : False := by
  obtain ⟨q,quad,mask⟩ := mask_quadratic A.deg
  obtain ⟨D,du,dv⟩ := A.data mask hk hd ev hf hi
  have zeros := A.zero_count mask hk ev
  have counts : countZeros q∈[16,24,28,36,40] := by
    unfold AfterBalanced at cases
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  let j := fun x : Fin 128 => decide (heightParity (A.liftWord x).val=1)
  let g := fun x => heightParity (A.K x).val+bitpoly q x
  have b0 : j 0=true := by
    have e : A.liftWord 0=0 := by change A.K (unpack 0)=0; rw [show (unpack 0:Word 7)=0 by decide,map_zero]
    simp [j,e,heightParity,height,halfBit]; decide
  have bits (x : Fin 128) (nx : x.val≠0) : j x=decide (A.leftT x/2%2=1) := by
    have u := (A.posT hd x nx).1
    have w := weight_t (ev (A.liftWord x))
    have eq := four_height (ev (A.liftWord x))
    have z := ZMod.val_intCast (n:=2) (height (A.liftWord x).val)
    have lo := (halfBit (A.liftWord x).val).val_lt
    change _<2 at lo
    have iff : heightParity (A.liftWord x).val=1 ↔ A.leftT x/2%2=1 := by
      constructor
      · intro b; change ((height _):F)=1 at b
        rw [b,show (1:F).val=1 by decide] at z; omega
      · intro b; apply ZMod.val_injective
        rw [show (1:F).val=1 by decide]; change (ZMod.val ((height _):F))=1
        omega
    change decide (heightParity (A.liftWord x).val=1)=_
    simp only [iff]
  have sec (x : Fin 128) : g (unpack x.val)=fieldBit (j x ^^ (((quartics q).filter (monomialAt x.val)).length%2==1)) := by
    rw [bit_add,list_value]; change _+_=fieldBit (decide (heightParity (A.liftWord x).val=1))+_
    congr 1
    exact (by decide : ∀ t : F,t=fieldBit (decide (t=1))) _
  apply data_impossible D quad counts g (A.section_cubic ev mask) j b0 _ sec
  simpa only [du] using bits
end Cost.Aligned

theorem weight_le_fortyfour {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x : C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (cases : AfterBalanced (delta C) (Module.finrank F (radical C))) (c : C) : wt c.val≤44 := by
  have upper := weight_le_fortyeight hk hd hf hi ev c
  change wt c.val≤48 at upper
  by_contra! high
  have ec := ev c
  obtain ⟨i,⟨A⟩⟩ := Cost.chart_of_heavy hk hd ev hf hi (by unfold AfterBalanced at cases; omega) c (by omega)
  exact A.impossible hk hd ev hf hi cases
end Binary57
