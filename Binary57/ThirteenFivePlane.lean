import Binary57.ThirteenFiveFrame

namespace Binary57.ThirteenFive
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic EightOdd
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def planeShape (x:Word 8):Prop:=fiveSpace x ∧ x 3=x 7
instance (x:Word 8):Decidable (planeShape x):=by unfold planeShape; infer_instance

def twosWord (i:Fin 5):Word 8:=![maskP,maskB,maskD,bits8 160,bits8 192] i
def innerTwos (i:Fin 5):Bool:=i.val<2

theorem indexed_twos : ∀ x:Word 8,fiveSpace x→wt x=2→∃ i:Fin 5,twosWord i=x:=by decide +kernel

theorem twice_type {U:Submodule F (Word 8)} {Γ:Finset (Word 8)} (G:ModelInput.FrameProperties Γ)
    (noW:maskW∉U) (allIn:∀ x∈Γ,x∈U)
    (allTwo:∀ x∈U,wt x=2→x∈Γ) (i j:Fin 5) (ne:i≠j)
    (a:twosWord i∈Γ) (b:twosWord j∈Γ):innerTwos i≠innerTwos j:=by
  have eq:∀ i j:Fin 5,i≠j→innerTwos i=innerTwos j→
    twosWord i+twosWord j=maskW ∨ wt (twosWord i+twosWord j)=2:=by decide +kernel
  intro t
  have u:=U.add_mem (allIn _ a) (allIn _ b)
  rcases eq i j ne t with c|c
  · exact noW (c ▸ u)
  · have neq:twosWord i≠twosWord j:=fun z=>
      ne ((by decide +kernel : ∀ i j:Fin 5,twosWord i=twosWord j→i=j) i j z)
    exact G.avoids _ a _ b neq (allTwo _ u c)

def swapPairs (b:Bool):Equiv.Perm (Fin 8):=
  if b then (Equiv.swap 1 3).trans (Equiv.swap 2 4) else Equiv.refl _
def permD (j:Fin 3):Equiv.Perm (Fin 8):=![Equiv.refl _,Equiv.swap 6 7,Equiv.swap 5 7] j
def fivePerm (b:Bool) (j:Fin 3):Equiv.Perm (Fin 8):=(swapPairs b).trans (permD j)

theorem normalize_twos (i j:Fin 5) (d:innerTwos i≠innerTwos j):
    ∃ p:Equiv.Perm (Fin 8),
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute p x)) ∧
      Cost.permute p maskW=maskW ∧
      ((Cost.permute p (twosWord i)=maskP∧Cost.permute p (twosWord j)=maskD)∨
       (Cost.permute p (twosWord i)=maskD∧Cost.permute p (twosWord j)=maskP)):=by
  have find : ∀ i j:Fin 5,innerTwos i≠innerTwos j→
    ∃ b:Bool,∃ k:Fin 3,
      ((Cost.permute (fivePerm b k) (twosWord i)=maskP∧Cost.permute (fivePerm b k) (twosWord j)=maskD)∨
       ((Cost.permute (fivePerm b k) (twosWord i)=maskD∧Cost.permute (fivePerm b k) (twosWord j)=maskP))):=by
       decide +kernel
  obtain ⟨b,k,h⟩:=find i j d
  have law : ∀ b:Bool,∀ j:Fin 3,
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute (fivePerm b j) x)) ∧
      Cost.permute (fivePerm b j) maskW=maskW:=by decide +kernel
  exact ⟨fivePerm b k,(law b k).1,(law b k).2,h⟩

theorem complement_coordinate (U:Submodule F (Word 8)) (dim:Module.finrank F U=4)
    (inU:∀ x∈U,fiveSpace x) (noW:maskW∉U)
    (mP:maskP∈U) (mD:maskD∈U)
    (only:∀ x∈U,wt x=2→x=maskP∨x=maskD)
    (cover:∀ x:Word 8,fiveSpace x→x∈U∨x+maskW∈U):
    ∃ p:Equiv.Perm (Fin 8),
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute p x)) ∧
      Cost.permute p maskW=maskW ∧
      (∀ x:Word 8,x∈U↔planeShape (Cost.permute p x)):=by
  let a:=bits8 184
  have mA:a∈U:=by
    have c:=cover a (by decide)
    apply c.resolve_right
    intro h
    have e:a+maskW+maskP=bits8 160:=by decide
    have u:bits8 160∈U:=e ▸ U.add_mem h mP
    exact (by decide : ¬(bits8 160=maskP∨bits8 160=maskD)) (only _ u (by decide))
  let v:=bits8 51
  let P (b:Bool):Equiv.Perm (Fin 8):=if b then Equiv.swap 3 4 else Equiv.refl _
  have z : ∀ b:Bool,
      (∀ x:Word 8,fiveSpace x↔fiveSpace (Cost.permute (P b) x)) ∧
      Cost.permute (P b) maskW=maskW ∧ Cost.permute (P b) maskP=maskP ∧
      Cost.permute (P b) maskD=maskD ∧ Cost.permute (P b) a=a:=by decide +kernel
  have choose : ∃ b:Bool,v∈U.map (Cost.permute (P b)).toLinearMap:=by
    rcases cover v (by decide) with v0|v1
    · refine ⟨false,⟨v,v0,?_⟩⟩
      decide
    · refine ⟨true,⟨v+maskW+maskP,U.add_mem v1 mP,?_⟩⟩
      decide
  obtain ⟨b,hv⟩:=choose
  let V:=Cost.permute (P b)
  let U':=U.map V.toLinearMap
  have Pa:maskP∈U':=⟨maskP,mP,(z b).2.2.1⟩
  have Pd:maskD∈U':=⟨maskD,mD,(z b).2.2.2.1⟩
  have Aa:a∈U':=⟨a,mA,(z b).2.2.2.2⟩
  have B:∀ x:Word 8,planeShape x→x∈U':=by
    have each : ∀ x:Word 8,planeShape x→∃ (i j k l:F),i • maskP+j • maskD+k • a+l • v=x:=by decide +kernel
    intro x h
    obtain ⟨i,j,k,l,rfl⟩:=each x h
    exact U'.add_mem (U'.add_mem (U'.add_mem (U'.smul_mem i Pa) (U'.smul_mem j Pd)) (U'.smul_mem k Aa)) (U'.smul_mem l hv)
  have noU:maskW∉U':=fun m=>by
    obtain ⟨x,h,e⟩:=m
    exact noW (V.injective (e.trans (z b).2.1.symm) ▸ h)
  have checkx : ∀ x:Word 8,fiveSpace x→¬planeShape x→planeShape (x+maskW):=by decide +kernel
  have both (x:Word 8):x∈U'↔planeShape x:=by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩:=h
      have yV:fiveSpace x:=e ▸ ((z b).1 _).mp (inU _ hy)
      by_contra c
      have a0:=B (x+maskW) (checkx x yV c)
      have hh:=U'.add_mem (show x∈U' from ⟨y,hy,e⟩) a0
      rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at hh
      exact noU hh
    · exact B x
  refine ⟨P b,(z b).1,(z b).2.1,fun x=>?_⟩
  have e:x∈U↔V x∈U':=⟨fun h=>⟨x,h,rfl⟩,fun ⟨y,m,e⟩=>V.injective e ▸ m⟩
  exact e.trans (both (V x))

end Binary57.ThirteenFive
