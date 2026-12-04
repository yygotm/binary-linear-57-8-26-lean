import Binary57.TenParityRelation
namespace Binary57.TenComplement
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

abbrev Slots := Unit⊕(Fin 3×Fin 3)

structure Ordering (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (f:Fin 4≃{x:Word 3 // l x=1}) (i:Fin 4) where
  slot : Slots≃Fin 10
  other : Fin 3 ≃ {j:Fin 4 // j≠i}
  single : labels Q l par f (slot (Sum.inl ()))=i
  triple : ∀ j k:Fin 3,labels Q l par f (slot (Sum.inr (j,k)))=(other j).val

theorem ordering (Q:Word 10→ₗ[F] Word 3) (l:Word 3→ₗ[F] F) (par:l.comp Q=parity)
    (f:Fin 4≃{x:Word 3 // l x=1}) (i:Fin 4)
    (at1:(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f i).val)).card=1)
    (at3:∀ k:Fin 4,k≠i→(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f k).val)).card=3) :
    Nonempty (Ordering Q l par f i) := by
  let g:=labels Q l par f
  let S (k:Fin 4):Finset (Fin 10):=Finset.univ.filter (fun j=>g j=k)
  have eq (k:Fin 4):
      S k=(Finset.univ.filter (fun j:Fin 10=>Q (unit 10 j)=(f k).val)):=by
    ext j
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←label_point Q l par f j]
    change g j=k ↔ (f (g j)).val=(f k).val
    exact ⟨fun h=>congrArg (fun x=>(f x).val) h,fun h=>f.injective (Subtype.ext h)⟩
  obtain ⟨j,hj⟩:=Finset.card_eq_one.mp (show (S i).card=1 by rw [eq]; exact at1)
  have j0:g j=i:=by
    have h:j∈S i:=by rw [hj]; simp
    exact (Finset.mem_filter.mp h).2
  have ci:Fintype.card {k:Fin 4 // k≠i}=3:=by
    rw [Fintype.card_subtype]
    have e:(Finset.univ.filter (fun k:Fin 4=>k≠i))=Finset.univ.erase i:=by ext k; simp
    rw [e,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  let a:Fin 3≃{k:Fin 4 // k≠i}:=(Fintype.equivFinOfCardEq ci).symm
  have c (k:Fin 3):Fintype.card (↥(S (a k).val))=3:=by
    rw [Fintype.card_coe,eq]
    exact at3 _ (a k).property
  let b (k:Fin 3):Fin 3≃↥(S (a k).val):=(Fintype.equivFinOfCardEq (c k)).symm
  let t (x:Slots):Fin 10:=x.elim (fun _=>j) (fun u=>(b u.1 u.2).val)
  have tk (k r:Fin 3):g (t (Sum.inr (k,r)))=(a k).val:=(Finset.mem_filter.mp (b k r).property).2
  have ti:Function.Injective t:=by
    intro x y e
    rcases x with _|⟨u,v⟩ <;> rcases y with _|⟨r,s⟩
    · rfl
    · have k:=congrArg g e; change g j=g (t (Sum.inr (r,s))) at k
      rw [j0,tk] at k
      exact ((a r).property k.symm).elim
    · have k:=congrArg g e; change g (t (Sum.inr (u,v)))=g j at k
      rw [j0,tk] at k
      exact ((a u).property k).elim
    · have k:=congrArg g e
      rw [tk,tk] at k
      have h:u=r:=a.injective (Subtype.ext k)
      subst r
      have vv:v=s:=(b u).injective (Subtype.ext e)
      subst s
      rfl
  have ON:Function.Surjective t:=by
    intro v
    by_cases z:g v=i
    · have inc:v∈S i:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
      rw [hj,Finset.mem_singleton] at inc
      exact ⟨Sum.inl (),inc.symm⟩
    · let k:{u:Fin 4 // u≠i}:=⟨g v,z⟩
      obtain ⟨s,hs⟩:=a.surjective k
      have e:(a s).val=g v:=congrArg Subtype.val hs
      let V:S (a s).val:=⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩⟩
      obtain ⟨h,hh⟩:=(b s).surjective V
      exact ⟨Sum.inr (s,h),congrArg Subtype.val hh⟩
  exact ⟨⟨Equiv.ofBijective t ⟨ti,ON⟩,a,j0,tk⟩⟩

namespace Ordering
variable {Q:Word 10→ₗ[F] Word 3} {l:Word 3→ₗ[F] F} {par:l.comp Q=parity}
    {f:Fin 4≃{x:Word 3 // l x=1}} {i:Fin 4} (O:Ordering Q l par f i)

def center : Fin 10:=O.slot (Sum.inl ())
def axis (u v:Fin 3):Fin 10:=O.slot (Sum.inr (u,v))

theorem sum_triple (x:Word 10) (hx:Q x=0) (u:Fin 3):
    (∑ v:Fin 3,x (O.axis u v))=x O.center := by
  have eq:=block_parity_equal Q l par f x hx (O.other u).val i
  have lft:(Finset.univ.filter (fun k:Fin 10=>labels Q l par f k=(O.other u).val))=
      Finset.univ.image (O.axis u) := by
    ext k
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨s,rfl⟩:=O.slot.surjective k
    cases s with
    | inl e =>
      cases e
      rw [O.single]
      constructor
      · intro he; exact ((O.other u).property he.symm).elim
      · rintro ⟨j,h⟩
        cases O.slot.injective h
    | inr v =>
      obtain ⟨a,b⟩:=v
      rw [O.triple]
      constructor
      · intro k
        have h:a=u:=O.other.injective (Subtype.ext k)
        subst a
        exact ⟨b,rfl⟩
      · rintro ⟨j,h⟩
        have a' :u=a:=congrArg (fun s:Slots=>s.elim (fun _=>0) Prod.fst) (O.slot.injective h)
        rw [a']
  have rgt:(Finset.univ.filter (fun k:Fin 10=>labels Q l par f k=i))={O.center} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    obtain ⟨s,rfl⟩:=O.slot.surjective k
    cases s with
    | inl e => cases e; rw [O.single]; exact ⟨fun _=>rfl,fun _=>rfl⟩
    | inr v =>
      obtain ⟨a,b⟩:=v
      rw [O.triple]
      constructor
      · intro h; exact ((O.other a).property h).elim
      · intro h
        have h':Sum.inr (a,b)=Sum.inl ():=O.slot.injective h
        cases h'
  rw [lft,rgt,Finset.sum_singleton,Finset.sum_image] at eq
  · exact eq
  · intro v _ w _ h
    exact congrArg (fun s:Slots=>s.elim (fun _=>0) Prod.snd) (O.slot.injective h)

end Ordering
end Binary57.TenComplement
