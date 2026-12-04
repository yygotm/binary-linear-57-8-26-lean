import Binary57.SixSectionUnits
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic Symplectic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57}

theorem polar_against_perp (hr:Module.finrank F (radical C)=0) (c d z:C) (cd:dot c.val d.val=1)
    (van:∀ x:C,dot x.val c.val=0 → dot z.val x.val=0) : z=0 ∨ z=c:=by
  have inj:Function.Injective (Marks.polarMap C):=LinearMap.ker_eq_bot.mp ((polar_ker C).trans (Submodule.finrank_eq_zero.mp hr))
  have form (x:C):dot x.val z.val=dot x.val c.val*dot d.val z.val:=by
    rcases Binary60.Low.bitCases (dot x.val c.val) with k|k
    · rw [k,zero_mul,dot_comm x.val z.val]; exact van x k
    · have o:dot (x+d).val c.val=0:=by rw [Submodule.coe_add,dot_add_left,k,dot_comm d.val c.val,cd]; decide
      have v:=van (x+d) o; rw [dot_comm z.val (x+d).val,Submodule.coe_add,dot_add_left] at v
      rw [k,one_mul]; exact (by decide : ∀ a b:F,a+b=0 → a=b) _ _ v
  rcases Binary60.Low.bitCases (dot d.val z.val) with k|k
  · left; apply inj; rw [map_zero]; apply LinearMap.ext; intro x; change dot x.val z.val=0; rw [form,k,mul_zero]
  · right; apply inj; apply LinearMap.ext; intro x; change dot x.val z.val=dot x.val c.val; rw [form,k,mul_one]

theorem slice_bits_add (c d:C) (cd:dot c.val d.val=1) (e t:C) (x:Slice c d cd):
    sliceBits c d cd e x+sliceBits c d cd t x=heightParity x.val.val*dot x.val.val (e+t).val:=by
  simp only [sliceBits,Submodule.coe_add,dot_add_right]
  exact (by decide : ∀ f q a b:F,f*(q+a)+f*(q+b)=f*(a+b)) _ _ _ _

theorem six_unit_inj (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (six:(nonsing C).card=6)
    (c d e t:C) (cd:dot c.val d.val=1) (ce:dot c.val e.val=1) (ct:dot c.val t.val=1)
    (gc:c∈goods C) (ge:e∈goods C) (gt:t∈goods C)
    (same:∀ x:Slice c d cd,sliceBits c d cd e x=sliceBits c d cd t x): e=t:=by
  have perp:dot (e+t).val c.val=0:=by rw [Submodule.coe_add,dot_add_left,dot_comm e.val c.val,dot_comm t.val c.val,ce,ct]; decide
  have van (x:C) (ox:dot x.val c.val=0):dot (e+t).val x.val=0:=by
    rw [←slice_extended hk ev hr c d cd (e+t) x perp ox]
    apply Finset.sum_eq_zero; intro y _
    rw [←slice_bits_add,same,show ∀ a:F,a+a=0 by decide,zero_mul]
  rcases polar_against_perp hr c d (e+t) cd van with zero|sum
  · calc
      e=e+(t+t):=by rw [twice_codeword,add_zero]
      _=t:=by rw [←add_assoc,zero,zero_add]
  · have eq:c+e=t:=by rw [←sum,add_right_comm,twice_codeword e,zero_add]
    have a:=(six_cross hk hd ev hf hi ell hr six gc ge ce).2
    rw [eq] at a; have b:=(six_mass hk hd ev hf hi ell hr six gt).1; omega

theorem six_unit_triple (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (ell:delta C=120) (hr:Module.finrank F (radical C)=0) (six:(nonsing C).card=6)
    (c d e t:C) (cd:dot c.val d.val=1) (ce:dot c.val e.val=1) (ct:dot c.val t.val=1)
    (gc:c∈goods C) (gd:d∈goods C) (ge:e∈goods C) (gt:t∈goods C) (de:d≠e) (dt:d≠t) (et:e≠t):
    dot (d+e).val (d+t).val=1:=by
  obtain ⟨a,ha⟩:=six_slice_unit hk hd ev hf hi ell hr six c d d cd cd gc gd
  obtain ⟨b,hb⟩:=six_slice_unit hk hd ev hf hi ell hr six c d e cd ce gc ge
  obtain ⟨z,hz⟩:=six_slice_unit hk hd ev hf hi ell hr six c d t cd ct gc gt
  have sep (u v:C) (cu:dot c.val u.val=1) (cv:dot c.val v.val=1) (gu:u∈goods C) (gv:v∈goods C) (uv:u≠v)
      (a b:Slice c d cd) (ra:∀ x,sliceBits c d cd u x=if x=a then 1 else 0)
      (rb:∀ x,sliceBits c d cd v x=if x=b then 1 else 0):a≠b:=by
    rintro rfl; exact uv (six_unit_inj hk hd ev hf hi ell hr six c d u v cd cu cv gc gu gv (fun x=>(ra x).trans (rb x).symm))
  have ab:=sep d e cd ce gd ge de a b ha hb; have az:=sep d t cd ct gd gt dt a z ha hz; have bz:=sep e t ce ct ge gt et b z hb hz
  have op (u:C) (cu:dot c.val u.val=1):dot (d+u).val c.val=0:=by
    rw [Submodule.coe_add,dot_add_left,dot_comm d.val c.val,dot_comm u.val c.val,cd,cu]; decide
  rw [←slice_extended hk ev hr c d cd (d+e) (d+t) (op e ce) (op t ct)]
  have row (x:Slice c d cd):heightParity x.val.val*dot x.val.val (d+e).val*dot x.val.val (d+t).val=(if x=a then 1 else 0):=by
    have alg:∀ f u v:F,f*u*v=(f*u)*(f*v):=by decide
    rw [alg,←slice_bits_add,←slice_bits_add,ha,hb,hz]
    by_cases xa:x=a
    · subst x; rw [if_pos rfl,if_neg ab,if_neg az]; decide
    · rw [if_neg xa]; by_cases xb:x=b
      · subst x; rw [if_pos rfl,if_neg bz]; decide
      · rw [if_neg xb,add_zero,zero_mul]
  simp_rw [row]; simp
end Binary57.Marks
