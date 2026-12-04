import Binary57.AlignedSection
namespace Binary57.Cost.Aligned
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C : BinaryCode 57} {c : C} {i : Fin 9} (A : Aligned c i)

def liftWord (x : Fin 128) := A.K (unpack x.val)
def leftT (x : Fin 128) := (tval (A.liftWord x).val).toNat
def rightT (x : Fin 128) := (tval (A.liftWord x+c).val).toNat

theorem unpack_nonzero (x : Fin 128) (ne : x.val≠0) : (unpack x.val : Word 7)≠0 := by
  intro h; apply ne; change cube7 x=0 at h
  have z : cube7 0=0 := by decide
  exact congrArg Fin.val (cube7.injective (h.trans z.symm))

theorem posT (hd : HasMinDistanceAtLeast C 26) (x : Fin 128) (ne : x.val≠0) :
    (A.leftT x:ℤ)=tval (A.liftWord x).val ∧ (A.rightT x:ℤ)=tval (A.liftWord x+c).val := by
  obtain ⟨a,b⟩ := A.apart (unpack_nonzero x ne)
  have ge (y : C) (ny : y≠0) : 0≤tval y.val := by
    have h := hd y.val y.property (fun e => ny (Subtype.ext e))
    unfold tval; omega
  exact ⟨Int.toNat_of_nonneg (ge _ a),Int.toNat_of_nonneg (ge _ b)⟩

theorem normalized_bit {q : Nat} (mask : ∀ t : Fin 64,fieldBit (q.testBit t.val)=A.Q (unpack t.val))
    (x : Fin 128) : halfBit (A.liftWord x).val=fieldBit (layerValue (heavyN i) q x.val) := by
  have h := A.form (unpack x.val); rw [split_number] at h
  change halfBit (A.liftWord x).val=_ at h
  rw [h,←mask ⟨x.val%64,Nat.mod_lt _ (by decide)⟩]
  have zero : A.Q 0=fieldBit (q.testBit 0) := by simpa only [Fin.val_zero,show (unpack 0:Word 6)=0 by decide] using (mask 0).symm
  rw [zero,layerValue,bit_add]
  congr 1
  by_cases n : heavyN i=46 <;> by_cases ge : x.val≥64 <;> cases b : q.testBit 0 <;>
    simp [n,ge,show (x.val<64) ↔ ¬x.val≥64 by omega,b,fieldBit]

theorem budget (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) :
    ∑ x,A.leftT x*A.rightT x=if heavyN i=48 then 31 else 50 := by
  let f := fun y : C => tval y.val*tval (y+c).val
  have sym (y : C) : f (y+c)=f y := by
    have eq : y+c+c=y := Subtype.ext (funext fun j => (by decide : ∀ a b : F,a+b+b=a) _ _)
    simp only [f,eq]; ring
  have cn : c≠0 := by intro z; have h := A.n; rw [z] at h; have := n_values i; simp [wt] at h; omega
  obtain ⟨j,active⟩ := active_bit cn
  have global := split_sum c j active f
  have localS := A.pair_sum hk f
  simp only [sym,Finset.sum_add_distrib] at localS global
  have sum : (∑ x : Fin 128,f (A.liftWord x))=∑ y∈Binary58.half C j,f y := by
    rw [←cube7.sum_comp (fun z : Word 7 => f (A.K z))] at localS
    change _=(∑ x : Fin 128,f (A.liftWord x))+(∑ x : Fin 128,f (A.liftWord x)) at localS
    omega
  have er := Finset.sum_erase_add (Binary58.half C j) f (by simp [Binary58.half] : (0:C)∈_)
  have er2 := Finset.sum_erase_add Finset.univ (fun x : Fin 128 => f (A.liftWord x)) (Finset.mem_univ 0)
  have zero : A.liftWord 0=0 := by change A.K (unpack 0)=0; rw [show (unpack 0:Word 7)=0 by decide,map_zero]
  rw [zero,sum] at er2
  have cap := section_budget hk ev hf hi c j active (A.n ▸ n_values i)
  change (∑ x∈(Binary58.half C j).erase 0,f x)=_ at cap
  have point (x : Fin 128) (hx : x∈Finset.univ.erase (0:Fin 128)) :
      ((A.leftT x*A.rightT x:Nat):ℤ)=f (A.liftWord x) := by
    obtain ⟨u,v⟩ := A.posT hd x (fun z => (Finset.mem_erase.mp hx).1 (Fin.ext z))
    rw [Nat.cast_mul,u,v]
  have eq := Finset.sum_congr rfl point
  have zt : A.leftT 0=0 := by simp [leftT,zero,tval_zero]
  have zsum := Finset.sum_erase_add Finset.univ (fun x : Fin 128 => ((A.leftT x*A.rightT x:Nat):ℤ)) (Finset.mem_univ 0)
  simp only [zt,zero_mul,Nat.cast_zero,add_zero] at zsum
  have castZ : ((∑ x : Fin 128,A.leftT x*A.rightT x:Nat):ℤ)=∑ x : Fin 128,((A.leftT x*A.rightT x:Nat):ℤ) := Nat.cast_sum _ _
  rw [A.n] at cap; split_ifs at cap ⊢ <;> omega

theorem data {q : Nat} (mask : ∀ t : Fin 64,fieldBit (q.testBit t.val)=A.Q (unpack t.val))
    (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x : C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) : ∃ D : PairData i q,D.u=A.leftT ∧ D.v=A.rightT := by
  refine ⟨⟨A.leftT,A.rightT,?_,?_,?_,?_,(A.budget hk hd ev hf hi).le⟩,rfl,rfl⟩
  · intro x nx; obtain ⟨u,v⟩ := A.posT hd x nx
    have e := outside_pair_sum ev c (A.liftWord x)
    have w := A.weights x; rw [outside_wt] at w
    change wt (puncture c.val C (A.liftWord x))=_ at w
    rw [w,A.n,←u,←v] at e; rcases n_values i with l|l <;> rw [l] at e ⊢ <;> omega
  · intro x nx; have u := (A.posT hd x nx).1
    have eq := A.normalized_bit mask x
    have w := weight_t (ev (A.liftWord x))
    unfold halfBit at eq
    have val := congrArg ZMod.val eq; rw [ZMod.val_natCast] at val
    change (hammingNorm (A.liftWord x).val:ℤ)=26+2*tval (A.liftWord x).val at w
    cases b : layerValue (heavyN i) q x.val <;> simp only [b] at * <;>
      simp [fieldBit,show (1:F).val=1 by decide] at val ⊢ <;> omega
  · intro n
    have b := mask 0; change fieldBit (q.testBit 0)=A.Q (unpack 0) at b
    rw [show (unpack 0:Word 6)=0 by decide,A.zero n] at b
    cases e : q.testBit 0 <;> simp [e,fieldBit] at b ⊢
  · have e : A.liftWord 0=0 := by change A.K (unpack 0)=0; rw [show (unpack 0:Word 7)=0 by decide,map_zero]
    simp [leftT,e,tval_zero]
end Binary57.Cost.Aligned
