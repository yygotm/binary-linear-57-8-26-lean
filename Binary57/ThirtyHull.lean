import Binary57.ThirtyEnumerator
import Binary57.SymplecticCode
namespace Binary57.Thirty
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 8192

def radHalf {n} (E : BinaryCode n) (ev : ∀ x:E,2∣wt x.val) : radical E →ₗ[F] F where
  toFun x := halfBit x.val.val
  map_add' x y := by
    change halfBit (x.val+y.val).val=_
    rw [halfBit_add ev,y.property x.val,add_zero]
  map_smul' b x := by
    rcases Binary60.Low.bitCases b with rfl|rfl <;> simp [halfBit]

private theorem monotone_length {n} {D E : BinaryCode n} (inc:D≤E) : effective D ≤ effective E := by
  unfold effective; apply Finset.sum_le_sum
  intro i _; split_ifs with h g g <;> try decide
  obtain ⟨x,nx⟩:=h
  exact False.elim (g ⟨⟨x.val,inc x.property⟩,nx⟩)

 

theorem has_pair {n} {E : BinaryCode n} (rk : rank E=6) (eff : effective E≤30)
    (hd : HasMinDistanceAtLeast E 14) (ev : ∀ x:E,2∣wt x.val) (e:E) (one:wt e.val=30) :
    ∃ a b:E,dot a.val b.val=1 := by
  by_contra! none
  have entire (x:E) : x∈radical E := fun y => (Binary60.Low.bitCases _).resolve_right (none y x)
  let embed : E→ₗ[F] radical E := LinearMap.id.codRestrict _ entire
  let l := (radHalf E ev).comp embed
  have atE : l e=1 := by change ((wt e.val/2:ℕ):F)=1; rw [one]; decide
  have nz : l≠0 := fun z => zero_ne_one ((congrArg (fun f:E→ₗ[F] F=>f e) z).symm.trans atE)
  let D := l.ker.map E.subtype
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have dr : rank D = Module.finrank F l.ker :=
    (Submodule.equivMapOfInjective E.subtype E.subtype_injective l.ker).finrank_eq.symm
  change Module.finrank F E=6 at rk
  have d5 : rank D=5 := by omega
  have sub : D≤E := by rintro x ⟨y,_,rfl⟩; exact y.property
  have large : HasMinDistanceAtLeast D 16 := by
    rintro x ⟨y,hy,rfl⟩ ny
    have l0 : ((wt y.val/2:ℕ):F)=0 := hy
    have div := (ZMod.natCast_eq_zero_iff (wt y.val/2) 2).mp l0
    have low:=hd _ y.property ny
    have even:=ev y
    change 14≤wt y.val at low; change 16≤wt y.val
    omega
  have g:=griesmer D 16 large
  change CodeArithmetic.g (rank D) 16 ≤ effective D at g
  rw [d5] at g; norm_num [CodeArithmetic.g] at g
  have len:=monotone_length sub; omega

 
theorem hull_dim {n} {E : BinaryCode n} (rk:rank E=6) (eff:effective E≤30)
    (hd:HasMinDistanceAtLeast E 14) (ev:∀ x:E,2∣wt x.val) (e:E) (one:wt e.val=30) :
    Module.finrank F (radical E) ≤ 4 := by
  obtain ⟨a,b,ab⟩:=has_pair rk eff hd ev e one
  let p := (Binary60.dotLin a.val).comp E.subtype
  let q := (Binary60.dotLin b.val).comp E.subtype
  have ba : p b=1 := (dot_comm _ _).trans ab
  have pn : p≠0 := by intro z; have h:=DFunLike.congr_fun z b; rw [ba] at h; exact one_ne_zero h
  have aa : a∈p.ker := Symplectic.alternating ev a
  let s := q.comp p.ker.subtype
  have sab : s ⟨a,aa⟩=1 := ab
  have sn : s≠0 := by intro z; have h:=DFunLike.congr_fun z ⟨a,aa⟩; rw [sab] at h; exact one_ne_zero h
  let K:=s.ker.map p.ker.subtype
  have dim := (Submodule.equivMapOfInjective p.ker.subtype p.ker.subtype_injective s.ker).finrank_eq
  change Module.finrank F s.ker=Module.finrank F K at dim
  have dp:=Module.Dual.finrank_ker_add_one_of_ne_zero pn
  have ds:=Module.Dual.finrank_ker_add_one_of_ne_zero (K:=F) (V₁:=(p.ker)) (f:=s) sn
  change Module.finrank F p.ker + 1 = Module.finrank F E at dp
  change Module.finrank F s.ker + 1 = Module.finrank F p.ker at ds
  have incl : radical E ≤ K := by
    intro x hx
    have ma : x∈p.ker := (dot_comm _ _).trans (hx a)
    exact ⟨⟨x,ma⟩,(dot_comm _ _).trans (hx b),rfl⟩
  have le:=Submodule.finrank_mono incl
  change Module.finrank F E=6 at rk; omega
end Binary57.Thirty
