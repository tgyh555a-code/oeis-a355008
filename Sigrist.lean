import Std

/-! OEIS A355008 (Rémy Sigrist). Stabilization and the least failure of coverage. -/

namespace Sigrist

abbrev Row := Nat → Prop

def product (A B : Row) (x : Nat) :=
  ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ u*v = x ∧ A u ∧ B v

def proper (A B : Row) (x : Nat) :=
  ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ u*v = x ∧ A u ∧ B v

open Classical in
noncomputable def count (p : Row) : Nat → Nat
  | 0 => 0
  | i+1 => count p i + if p (i+1) then 1 else 0

/-- Select the first n positive integers satisfying p, using the rank up to x. -/
def select (n : Nat) (p : Row) : Row :=
  fun x => 1 ≤ x ∧ p x ∧ count p x ≤ n

def row : Nat → Row
  | 0 => fun _ => False
  | 1 => fun x => x = 1
  | n+2 => select (n+2) (fun x => ¬product (row n) (row (n+1)) x)

theorem count_le (p : Row) (x : Nat) : count p x ≤ x := by
  induction x with
  | zero => simp [count]
  | succ x ih => rw [count]; split <;> omega

theorem small (n x : Nat) (hx : 1 ≤ x) (hn : x ≤ n+2) :
    row (n+2) x ↔ ¬product (row n) (row (n+1)) x := by
  rw [row]
  exact ⟨fun h => h.2.1, fun h => ⟨hx,h,Nat.le_trans (count_le _ x) hn⟩⟩

theorem separate (A B : Row) (x : Nat) (hx : 1 ≤ x) :
    product A B x ↔ (A 1 ∧ B x) ∨ (A x ∧ B 1) ∨ proper A B x := by
  constructor
  · rintro ⟨a,b,ha,hb,e,h1,h2⟩
    by_cases h : a = 1
    · subst a; simp at e; exact .inl ⟨h1,e ▸ h2⟩
    by_cases j : b = 1
    · subst b; simp at e; exact .inr (.inl ⟨e ▸ h1,h2⟩)
    exact .inr (.inr ⟨a,b,by omega,by omega,e,h1,h2⟩)
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩|⟨a,b,ha,hb,e,h1,h2⟩)
    · exact ⟨1,x,by omega,hx,by simp,ha,hb⟩
    · exact ⟨x,1,hx,by omega,by simp,ha,hb⟩
    · exact ⟨a,b,by omega,by omega,e,h1,h2⟩

theorem factor_bounds {a b x : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (e : a*b = x) :
    a+2 ≤ x ∧ b+2 ≤ x := by
  have h := Nat.mul_le_mul_left a hb
  have k := Nat.mul_le_mul_right b ha
  omega

theorem one_step (n : Nat) :
    row (n+2) 1 ↔ ¬(row n 1 ∧ row (n+1) 1) := by
  have h : ¬proper (row n) (row (n+1)) 1 := by
    rintro ⟨a,b,ha,hb,e,_⟩
    have := factor_bounds ha hb e
    omega
  rw [small _ _ (by decide) (by omega),separate _ _ _ (by decide)]
  simp [h]

theorem ones (k : Nat) : ¬row (3*k) 1 ∧ row (3*k+1) 1 ∧ row (3*k+2) 1 := by
  induction k with
  | zero =>
    have z : ¬row 0 1 := by simp [row]
    have u : row 1 1 := by simp [row]
    exact ⟨z,u,(one_step 0).2 (fun h => z h.1)⟩
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+3 by omega]
    have a : ¬row (3*k+3) 1 := fun h => (one_step (3*k+1)).1 h ih.2
    have b := (one_step (3*k+2)).2 (fun h => a h.2)
    exact ⟨a,b,(one_step (3*k+3)).2 (fun h => a h.1)⟩

/-- These finite samples are well-defined before stabilization is proved. -/
def R : Row := fun x => row (3*x) x
def S : Row := fun x => row (3*x+1) x

def Stable (x : Nat) : Prop := ∀ k, x ≤ k →
  (row (3*k) x ↔ R x) ∧ (row (3*k+1) x ↔ S x) ∧ (row (3*k+2) x ↔ S x)

theorem translate {x : Nat} {A B C D : Row}
    (h : ∀ d, 2 ≤ d → d+2 ≤ x → (A d ↔ C d) ∧ (B d ↔ D d)) :
    proper A B x ↔ proper C D x := by
  constructor
  · rintro ⟨a,b,ha,hb,e,h1,h2⟩
    obtain ⟨u,v⟩ := factor_bounds ha hb e
    exact ⟨a,b,ha,hb,e,(h a ha u).1.mp h1,(h b hb v).2.mp h2⟩
  · rintro ⟨a,b,ha,hb,e,h1,h2⟩
    obtain ⟨u,v⟩ := factor_bounds ha hb e
    exact ⟨a,b,ha,hb,e,(h a ha u).1.mpr h1,(h b hb v).2.mpr h2⟩

theorem swap (A B : Row) (x : Nat) : proper A B x ↔ proper B A x := by
  constructor <;> rintro ⟨a,b,ha,hb,e,h1,h2⟩ <;> exact ⟨b,a,hb,ha,(Nat.mul_comm _ _).trans e,h2,h1⟩

def P (x : Nat) := proper R S x
def Q (x : Nat) := proper S S x

/-- Once proper factors have settled, the only feedback at x comes from 1 times x. -/
theorem update (x : Nat) (hx : 2 ≤ x)
    (ih : ∀ d, 2 ≤ d → d+2 ≤ x → Stable d) (k : Nat) (hk : x ≤ k+1) :
    (row (3*k+1) x ↔ ¬row (3*k) x ∧ ¬P x) ∧
    (row (3*k+2) x ↔ ¬row (3*k) x ∧ ¬P x) ∧
    (row (3*(k+1)) x ↔ (row (3*k) x ∨ P x) ∧ ¬Q x) := by
  cases k with
  | zero => omega
  | succ j =>
    let k := j+1
    have ee : 3*j+2+1 = 3*k := by omega
    have h1 := small (3*j+2) x (by omega) (by omega)
    rw [show 3*j+2+2 = 3*k+1 by omega, ee, separate _ _ _ (by omega)] at h1
    have u : proper (row (3*j+2)) (row (3*k)) x ↔ P x := by
      unfold P
      rw [swap]
      exact translate fun d hd hb => ⟨(ih d hd hb k (by omega)).1,(ih d hd hb j (by omega)).2.2⟩
    rw [u] at h1
    have h2 := small (3*k) x (by omega) (by omega)
    have v : proper (row (3*k)) (row (3*k+1)) x ↔ P x :=
      translate fun d hd hb => ⟨(ih d hd hb k (by omega)).1,(ih d hd hb k (by omega)).2.1⟩
    rw [separate _ _ _ (by omega),v] at h2
    have h3 := small (3*k+1) x (by omega) (by omega)
    have w : proper (row (3*k+1)) (row (3*k+2)) x ↔ Q x :=
      translate fun d hd hb => ⟨(ih d hd hb k (by omega)).2.1,(ih d hd hb k (by omega)).2.2⟩
    rw [show 3*k+1+2 = 3*(k+1) by omega, separate _ _ _ (by omega),w] at h3
    have hj := (ones j).2.2
    have ht := ones k
    grind

theorem stable (x : Nat) (hx : 1 ≤ x) : Stable x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · subst x
      intro k _
      have := ones k
      have := ones 1
      unfold R S
      grind
    have hu := update x (by omega) fun d hd hb => ih d (by omega) (by omega)
    have fixed (k : Nat) (hk : x ≤ k) :
        row (3*k) x ↔ (row (3*k) x ∨ P x) ∧ ¬Q x := by
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      have := (hu j hk).2.2
      grind
    have rs (k : Nat) (hk : x ≤ k) : row (3*k) x ↔ R x := by
      obtain ⟨t,rfl⟩ : ∃ t, k = x+t := ⟨k-x,by omega⟩
      clear hk
      induction t with
      | zero => rfl
      | succ t hi =>
        exact (hu (x+t) (by omega)).2.2.trans ((fixed (x+t) (by omega)).symm.trans hi)
    intro k hk
    have h := hu k (by omega)
    have b := (hu x (by omega)).1
    have a := rs k hk
    unfold R at a
    unfold R S
    grind

theorem laws (x : Nat) (hx : 2 ≤ x) :
    (S x ↔ ¬R x ∧ ¬P x) ∧ (R x ↔ (R x ∨ P x) ∧ ¬Q x) := by
  have h := update x hx (fun d hd _ => stable d (by omega)) x (by omega)
  exact ⟨h.1,((stable x (by omega) (x+1) (by omega)).1.symm.trans h.2.2)⟩

def gap (x : Nat) := ¬R x ∧ ¬S x

theorem missing (x : Nat) (hx : 2 ≤ x) : gap x ↔ P x ∧ Q x := by
  have := laws x hx
  unfold gap
  grind

/-- Positive indices through a cutoff can be computed independently of larger numbers.
    Bit i represents membership of i, with bit 0 unused. -/
def Encodes (N code : Nat) (A : Row) :=
  ∀ i, 1 ≤ i → i ≤ N → (code.testBit i = true ↔ A i)

def hit (a b x : Nat) : Nat → Bool
  | 0 => false
  | j+1 =>
    (decide (x % (j+1) = 0) && a.testBit (j+1) && b.testBit (x/(j+1))) || hit a b x j

theorem hit_iff {a b N x : Nat} {A B : Row}
    (ha : Encodes N a A) (hb : Encodes N b B) (hx : 1 ≤ x) (hn : x ≤ N)
    (t : Nat) (ht : t ≤ x) :
    hit a b x t = true ↔ ∃ i j, 1 ≤ i ∧ i ≤ t ∧ 1 ≤ j ∧ i*j = x ∧ A i ∧ B j := by
  induction t with
  | zero =>
    rw [hit]
    constructor
    · simp
    · rintro ⟨_,_,_,_,_⟩; omega
  | succ t ih =>
    rw [hit,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih (by omega)]
    constructor
    · rintro (⟨⟨e,h1⟩,h2⟩|⟨i,j,h1,h2,r⟩)
      · have hp := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)
        have hq : 1 ≤ x/(t+1) := Nat.div_pos ht (by omega)
        exact ⟨t+1,x/(t+1),by omega,(Nat.le_refl _),hq,hp,(ha _ (by omega) (by omega)).mp h1,
          (hb _ hq (Nat.le_trans (Nat.div_le_self _ _) hn)).mp h2⟩
      · exact ⟨i,j,h1,by omega,r⟩
    · rintro ⟨i,j,hi,hij,hj,e,h1,h2⟩
      by_cases h : i = t+1
      · subst i
        have jn : j ≤ N := Nat.le_trans (Nat.le_of_dvd hx ⟨t+1,by rw [Nat.mul_comm,e]⟩) hn
        left
        rw [← e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by omega)]
        exact ⟨⟨rfl,(ha _ hi (by omega)).mpr h1⟩,(hb _ hj jn).mpr h2⟩
      · exact .inr ⟨i,j,hi,by omega,hj,e,h1,h2⟩

def divisors (x : Nat) : Nat → List Nat
  | 0 => []
  | j+1 =>
    if x % (j+1) = 0 then (j+1) :: divisors x j else divisors x j

def quick (a b x t : Nat) := (divisors x t).any fun i => a.testBit i && b.testBit (x/i)

theorem quick_eq (a b x t : Nat) : quick a b x t = hit a b x t := by
  unfold quick
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [divisors,hit]
    split <;> simp_all

def scan (a b n : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let z := scan a b n i
    if quick a b (i+1) (i+1) then z
    else (z.1+1, if z.1 < n then z.2 ||| 2^(i+1) else z.2)

theorem scan_ok {a b N : Nat} {A B : Row}
    (ha : Encodes N a A) (hb : Encodes N b B) (n t : Nat) (ht : t ≤ N) :
    (scan a b n t).1 = count (fun x => ¬product A B x) t ∧
    Encodes t (scan a b n t).2 (select n (fun x => ¬product A B x)) ∧
    (∀ i, t < i → (scan a b n t).2.testBit i = false) := by
  classical
  induction t with
  | zero =>
    refine ⟨rfl,?_,?_⟩
    · intro i h h'; omega
    · intro i _; simp [scan]
  | succ t ih =>
    obtain ⟨c,s,l⟩ := ih (by omega)
    have h : hit a b (t+1) (t+1) = true ↔ product A B (t+1) := by
      rw [hit_iff ha hb (by omega) ht _ (Nat.le_refl _)]
      constructor
      · rintro ⟨i,j,hi,_,r⟩; exact ⟨i,j,hi,r⟩
      · rintro ⟨i,j,hi,hj,e,r⟩
        exact ⟨i,j,hi,Nat.le_of_dvd (by omega) ⟨j,e.symm⟩,hj,e,r⟩
    have low := l (t+1) (by omega)
    rw [scan,count]
    simp only [quick_eq,h,c]
    refine ⟨?_,?_,?_⟩
    · split <;> simp_all
    · intro i hi hil
      by_cases he : i = t+1
      · subst i
        simp only [select,count]
        split <;> simp_all <;> split <;> simp_all <;> omega
      · have j := s i hi (by omega)
        split
        · exact j
        split
        · rw [Nat.testBit_or,Nat.testBit_two_pow]
          simp [Ne.symm he,j]
        · exact j
    · intro i hi
      have j := l i (by omega)
      split
      · exact j
      split
      · rw [Nat.testBit_or,Nat.testBit_two_pow]
        simp [show t+1 ≠ i by omega,j]
      · exact j

def sim (N : Nat) : Nat → Nat × Nat
  | 0 => (0,2)
  | n+1 =>
    let s := sim N n
    (s.2,(scan s.1 s.2 (n+2) N).2)

theorem sim_ok (N n : Nat) :
    Encodes N (sim N n).1 (row n) ∧ Encodes N (sim N n).2 (row (n+1)) := by
  induction n with
  | zero =>
    constructor
    · intro i _ _; simp [sim,row]
    · intro i _ _
      change (2^1 : Nat).testBit i = true ↔ i = 1
      rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [row]
    exact (scan_ok ih.1 ih.2 (n+2) N (Nat.le_refl _)).2.1

def red : Nat := 30642663425146472023889000
def blue : Nat := 46728589030189795157306262

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem certificate : sim 85 255 = (red,blue) := by
  decide +kernel

theorem masks : Encodes 85 red R ∧ Encodes 85 blue S := by
  have t := sim_ok 85 255
  rw [certificate] at t
  constructor
  · intro i hi hn
    exact (t.1 i hi hn).trans (stable i hi 85 hn).1
  · intro i hi hn
    exact (t.2 i hi hn).trans (stable i hi 85 hn).2.1

theorem seeds : R 15 ∧ S 9 ∧ S 51 ∧ S 85 ∧ S 2 ∧ R 3 := by
  exact ⟨(masks.1 15 (by decide) (by decide)).mp (by decide),
         (masks.2 9 (by decide) (by decide)).mp (by decide),
         (masks.2 51 (by decide) (by decide)).mp (by decide),
         (masks.2 85 (by decide) (by decide)).mp (by decide),
         (masks.2 2 (by decide) (by decide)).mp (by decide),
         (masks.1 3 (by decide) (by decide)).mp (by decide)⟩

theorem gap765 : gap 765 := by
  obtain ⟨r,s,t,u,_⟩ := seeds
  exact (missing _ (by decide)).2
    ⟨⟨15,51,by decide,by decide,rfl,r,t⟩,⟨9,85,by decide,by decide,rfl,s,u⟩⟩

theorem eventually_absent (x : Nat) (hx : 1 ≤ x) (h : gap x) :
    ∀ n, 3*x ≤ n → ¬row n x := by
  intro n hn
  have z := stable x hx (n/3) (by omega)
  have : n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
  unfold gap at h
  grind

theorem no_partition : ¬(∀ x : Nat, 1 ≤ x → R x ∨ S x) :=
  fun part => (part 765 (by decide)).elim gap765.1 gap765.2

theorem base : S 1 ∧ ¬R 1 := ⟨(ones 1).2.1,(ones 1).1⟩

theorem disjoint (x : Nat) (hx : 1 ≤ x) : ¬(R x ∧ S x) := by
  by_cases e : x = 1
  · subst x; exact fun h => base.2 h.1
  have := laws x (by omega)
  grind

theorem exclusion (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (sy : S y) :
    (S x → ¬R (x*y)) ∧ (R x → ¬S (x*y)) := by
  by_cases e : x = 1
  · subst x; rw [Nat.one_mul]
    exact ⟨fun _ h => disjoint y hy ⟨h,sy⟩,fun h => (base.2 h).elim⟩
  by_cases j : y = 1
  · subst y; rw [Nat.mul_one]
    exact ⟨fun h g => disjoint x hx ⟨g,h⟩,fun h g => disjoint x hx ⟨h,g⟩⟩
  have h := laws (x*y) (by have := Nat.mul_le_mul_right y hx; omega)
  constructor
  · intro u
    have : Q (x*y) := ⟨x,y,by omega,by omega,rfl,u,sy⟩
    grind
  · intro u
    have : P (x*y) := ⟨x,y,by omega,by omega,rfl,u,sy⟩
    grind

/-- Euclid's lemma on residues. Used with the separate condition 2 ≤ p. -/
def PrimeTest (p : Nat) :=
  ∀ a b : Fin p, a.val * b.val % p = 0 → a.val = 0 ∨ b.val = 0

theorem split_prime {p a b x : Nat} (hp : 2 ≤ p) (ht : PrimeTest p) (e : a*b = p*x) :
    (∃ u, a = p*u ∧ u*b = x) ∨ (∃ v, b = p*v ∧ a*v = x) := by
  have h : a % p = 0 ∨ b % p = 0 := by
    have t : (a*b)%p = 0 := by rw [e,Nat.mul_mod_right]
    rw [Nat.mul_mod] at t
    exact ht ⟨_,Nat.mod_lt a (by omega)⟩ ⟨_,Nat.mod_lt b (by omega)⟩ t
  rcases h with h|h
  · have ha : a = p*(a/p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    refine .inl ⟨a/p,ha,Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) ?_⟩
    rw [← Nat.mul_assoc,← ha,e]
  · have hb : b = p*(b/p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    refine .inr ⟨b/p,hb,Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) ?_⟩
    rw [Nat.mul_left_comm,← hb,e]

theorem lift_mixed (A B : Row) (p : Nat) (hp : 2 ≤ p) (ht : PrimeTest p) (x : Nat) (hx : 2 ≤ x)
    (h : ∀ u, 1 ≤ u → u < x → (A (p*u) ↔ A u) ∧ (B (p*u) ↔ B u)) :
    proper A B (p*x) ↔ (A p ∧ B x) ∨ (A x ∧ B p) ∨ proper A B x := by
  constructor
  · rintro ⟨a,b,ha,hb,e,aa,bb⟩
    rcases split_prime hp ht e with ⟨u,hu,eu⟩|⟨v,hv,ev⟩
    · have hu1 : 1 ≤ u := by cases u <;> simp_all
      by_cases q : u = 1
      · subst u; simp at eu; subst b; rw [hu,Nat.mul_one] at aa; exact .inl ⟨aa,bb⟩
      obtain ⟨f,_⟩ := factor_bounds (by omega) hb eu
      rw [hu] at aa
      exact .inr (.inr ⟨u,b,by omega,hb,eu,(h u (by omega) (by omega)).1.mp aa,bb⟩)
    · have hv1 : 1 ≤ v := by cases v <;> simp_all
      by_cases q : v = 1
      · subst v; simp at ev; subst a; rw [hv,Nat.mul_one] at bb; exact .inr (.inl ⟨aa,bb⟩)
      obtain ⟨_,f⟩ := factor_bounds ha (by omega) ev
      rw [hv] at bb
      exact .inr (.inr ⟨a,v,ha,by omega,ev,aa,(h v (by omega) (by omega)).2.mp bb⟩)
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨u,v,hu,hv,e,a,b⟩)
    · exact ⟨p,x,hp,hx,rfl,a,b⟩
    · exact ⟨x,p,hx,hp,Nat.mul_comm _ _,a,b⟩
    have g := factor_bounds hu hv e
    exact ⟨p*u,v,by have := Nat.mul_le_mul hp hu; omega,hv,by rw [Nat.mul_assoc,e],(h u (by omega) (by omega)).1.mpr a,b⟩

theorem preserve (p : Nat) (hp : 2 ≤ p) (ht : PrimeTest p) (t : S p) (x : Nat) (hx : 1 ≤ x) :
    (R (p*x) ↔ R x) ∧ (S (p*x) ↔ S x) := by
  have f := disjoint p (by omega)
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · subst x; rw [Nat.mul_one]; have := base; grind
    have u := laws x (by omega)
    have v := laws (p*x) (by have := Nat.mul_le_mul hp hx; omega)
    have pp : P (p*x) ↔ R x ∨ P x := by
      unfold P
      rw [lift_mixed R S p hp ht x (by omega) (fun i hi hj => ih i hj hi)]
      grind
    have q : Q (p*x) ↔ S x ∨ Q x := by
      unfold Q
      rw [lift_mixed S S p hp ht x (by omega) (fun i hi hj => ⟨(ih i hj hi).2,(ih i hj hi).2⟩)]
      grind
    grind

theorem powers (x j : Nat) (hx : 1 ≤ x) :
    (R (2^j*x) ↔ R x) ∧ (S (2^j*x) ↔ S x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc]
    have h := preserve 2 (by decide) (by unfold PrimeTest; decide)
      seeds.2.2.2.2.1 (2^j*x) (Nat.mul_pos (Nat.two_pow_pos _) hx)
    exact ⟨h.1.trans ih.1,h.2.trans ih.2⟩

theorem infinite_gaps (j : Nat) : gap (2^j*765) := by
  have h := powers 765 j (by decide)
  exact ⟨fun r => gap765.1 (h.1.mp r),fun s => gap765.2 (h.2.mp s)⟩

theorem unbounded (n : Nat) : ∃ a b c, n < a ∧ R a ∧ n < b ∧ S b ∧ n < c ∧ gap c := by
  have h : n < 2^n := Nat.lt_two_pow_self
  exact ⟨2^n*3,2^n*1,2^n*765,by omega,
    (powers 3 n (by decide)).1.mpr seeds.2.2.2.2.2,by omega,
    (powers 1 n (by decide)).2.mpr base.1,by omega,infinite_gaps n⟩

theorem small_blue (x : Nat) (hx : 2 ≤ x) (h : S x) :
    9 ≤ x ∨ 2 ∣ x ∨ 7 ∣ x := by
  by_cases e : 9 ≤ x
  · exact .inl e
  have h3 := (masks.1 3 (by decide) (by decide)).1 (by decide)
  have h5 := (masks.1 5 (by decide) (by decide)).1 (by decide)
  have j := disjoint x (by omega)
  have : x = 3 ∨ x = 5 ∨ 2 ∣ x ∨ 7 ∣ x := by omega
  grind

theorem no_red_prime {p a b d : Nat} (hp : 2 ≤ p) (t : PrimeTest p)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (sa : S a) (sb : S b) (rp : R p) (sd : S d)
    (e : a*b = p*d) (prev : ∀ u, 1 ≤ u → u < a*b → ¬gap u) : False := by
  rcases split_prime hp t e with ⟨u,h,g⟩ | ⟨u,h,g⟩
  · have hu : 1 ≤ u := by cases u <;> simp_all
    have lt : u < a*b := by
      have z := Nat.mul_le_mul_right u hp
      have bnd := factor_bounds ha hb (rfl : a*b = a*b)
      omega
    have absent : ¬S u := fun su => (exclusion p u (by omega) hu su).2 rp (h ▸ sa)
    have ru : R u := by exact Classical.byContradiction fun hn => prev u hu lt ⟨hn,absent⟩
    exact (exclusion u b hu (by omega) sb).2 ru (g.symm ▸ sd)
  · have hu : 1 ≤ u := by cases u <;> simp_all
    have lt : u < a*b := by
      have z := Nat.mul_le_mul_right u hp
      have bnd := factor_bounds ha hb (rfl : a*b = a*b)
      omega
    have absent : ¬S u := fun su => (exclusion p u (by omega) hu su).2 rp (h ▸ sb)
    have ru : R u := by exact Classical.byContradiction fun hn => prev u hu lt ⟨hn,absent⟩
    rw [Nat.mul_comm] at g
    exact (exclusion u a hu (by omega) sa).2 ru (g.symm ▸ sd)

theorem finite_check : ∀ a b : Fin 86, 2 ≤ a.val → 2 ≤ b.val →
    blue.testBit a.val = true → blue.testBit b.val = true → a.val*b.val < 765 →
    hit red blue (a.val*b.val) 85 = false := by
  decide +kernel

theorem witness_hit (c d n : Nat) (hc : 1 ≤ c) (hn : c ≤ n)
    (rc : red.testBit c = true) (bd : blue.testBit d = true) :
    hit red blue (c*d) n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hit,Bool.or_eq_true]
    by_cases e : c = n+1
    · left
      rw [← e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hc,rc,bd]
      rfl
    · exact .inr (ih (by omega))

/-- At a first gap below 765 all four factors would lie between 9 and 85. -/
theorem minimal (m : Nat) (hm : 1 ≤ m) (h : gap m) : 765 ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    apply Nat.le_of_not_gt
    intro lt
    have prev (u : Nat) (hu : 1 ≤ u) (hl : u < m) : ¬gap u := by
      intro g
      have := ih u hl hu g
      omega
    have two : 2 ≤ m := by
      by_cases e : m = 1
      · subst m; exact (h.2 base.1).elim
      omega
    have nodiv (p : Nat) (hp : 2 ≤ p) (t : PrimeTest p) (s : S p) : ¬p ∣ m := by
      rintro ⟨u,e⟩
      have hu : 1 ≤ u := by cases u <;> simp_all
      have z := Nat.mul_le_mul_right u hp
      have hv := preserve p hp t s u hu
      rw [← e] at hv
      exact prev u hu (by omega) ⟨fun r => h.1 (hv.1.mpr r),fun l => h.2 (hv.2.mpr l)⟩
    have n2 := nodiv 2 (by decide) (by unfold PrimeTest; decide) seeds.2.2.2.2.1
    have n7 := nodiv 7 (by decide) (by unfold PrimeTest; decide)
      ((masks.2 7 (by decide) (by decide)).1 (by decide))
    have big (x : Nat) (hx : 2 ≤ x) (sx : S x) (d : x ∣ m) : 9 ≤ x :=
      (small_blue x hx sx).resolve_right fun o => o.elim
        (fun t => n2 (Nat.dvd_trans t d)) (fun t => n7 (Nat.dvd_trans t d))
    obtain ⟨⟨c,d,hc,hd,f,rc,sd⟩,⟨a,b,ha,hb,e,sa,sb⟩⟩ := (missing m two).1 h
    have ba := big a ha sa ⟨b,e.symm⟩
    have bb := big b hb sb ⟨a,by rw [Nat.mul_comm,e]⟩
    have bd := big d hd sd ⟨c,by rw [Nat.mul_comm,f]⟩
    have bc : 9 ≤ c := by
      by_cases le : 9 ≤ c
      · exact le
      have even : ¬2 ∣ c := fun t => n2 (Nat.dvd_trans t ⟨d,f.symm⟩)
      have no7 : ¬7 ∣ c := fun t => n7 (Nat.dvd_trans t ⟨d,f.symm⟩)
      have test : PrimeTest c := by
        have z : c = 3 ∨ c = 5 := by omega
        rcases z with rfl|rfl <;> unfold PrimeTest <;> decide
      exact (no_red_prime hc test ha hb sa sb rc sd (e.trans f.symm)
        (by rw [e]; exact prev)).elim
    have upper {u v : Nat} (a9 : 9 ≤ u) (b9 : 9 ≤ v) (eq : u*v = m) : u ≤ 85 ∧ v ≤ 85 := by
      have := Nat.mul_le_mul_left u b9
      have := Nat.mul_le_mul_right v a9
      omega
    obtain ⟨ua,ub⟩ := upper ba bb e
    obtain ⟨uc,ud⟩ := upper bc bd f
    have chk : hit red blue (a*b) 85 = false := finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb
      ((masks.2 a (by omega) ua).2 sa) ((masks.2 b (by omega) ub).2 sb) (show a*b < 765 by omega)
    have pos := witness_hit c d 85 (by omega) uc
      ((masks.1 c (by omega) uc).2 rc) ((masks.2 d (by omega) ud).2 sd)
    rw [e,← f,pos] at chk
    contradiction

def entry (p : Row) (j x : Nat) := 1 ≤ x ∧ p x ∧ count p x = j

theorem count_mono (p : Row) {x y : Nat} (h : x ≤ y) : count p x ≤ count p y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst x; exact Nat.le_refl _
  | succ y ih =>
    by_cases e : x = y+1
    · subst x; exact Nat.le_refl _
    have := ih (by omega)
    rw [count]
    omega

theorem jump {p : Row} {x y : Nat} (h : x < y) (py : p y) :
    count p x < count p y := by
  cases y with
  | zero => omega
  | succ y =>
    have := count_mono p (show x ≤ y by omega)
    rw [count,ite_eq_left py]; omega

theorem unique_entry {p : Row} {j x y : Nat} (a : entry p j x) (b : entry p j y) : x = y := by
  have hx := a.2.2
  have hy := b.2.2
  by_cases h : x < y
  · have := jump h b.2.1; omega
  by_cases k : y < x
  · have := jump k a.2.1; omega
  omega

theorem has_entry (p : Row) (hp : ∀ n, ∃ m, n < m ∧ p m) (j : Nat) (hj : 1 ≤ j) :
    ∃ x, entry p j x := by
  have enough (k : Nat) : ∃ y, k ≤ count p y := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨m,hm,l⟩ := hp y
      have := jump hm l
      exact ⟨m,by omega⟩
  obtain ⟨y,hy⟩ := enough j
  induction y with
  | zero => rw [count] at hy; omega
  | succ y ih =>
    by_cases e : j ≤ count p y
    · exact ih e
    rw [count] at hy
    split at hy
    · rename_i h
      exact ⟨y+1,by omega,h,by rw [count,ite_eq_left h]; omega⟩
    · omega

theorem transfer {p q : Row} {x j : Nat} (a : entry p j x)
    (h : ∀ d, 1 ≤ d → d ≤ x → (q d ↔ p d)) : entry q j x := by
  have eq (y : Nat) (le : y ≤ x) : count q y = count p y := by
    induction y with
    | zero => rfl
    | succ i ih => rw [count,count,ih (by omega)]; rw [propext (h (i+1) (by omega) le)]
  exact ⟨a.1,(h _ a.1 (Nat.le_refl _)).2 a.2.1,(eq _ (Nat.le_refl _)).trans a.2.2⟩

/-- Each column stabilizes, with the same limit for both nonzero residues. -/
theorem columns (j : Nat) (hj : 1 ≤ j) :
    ∃ r s, entry R j r ∧ entry S j s ∧ ∀ k, max r s ≤ k →
      entry (row (3*k)) j r ∧ entry (row (3*k+1)) j s ∧ entry (row (3*k+2)) j s := by
  have ur (n : Nat) : ∃ r, n < r ∧ R r := by
    obtain ⟨a,_,_,h,u,_⟩ := unbounded n
    exact ⟨a,h,u⟩
  have us (n : Nat) : ∃ s, n < s ∧ S s := by
    obtain ⟨_,b,_,_,_,h,u,_⟩ := unbounded n
    exact ⟨b,h,u⟩
  obtain ⟨r,hr⟩ := has_entry R ur j hj
  obtain ⟨s,hs⟩ := has_entry S us j hj
  refine ⟨r,s,hr,hs,?_⟩
  intro k hk
  exact ⟨transfer hr fun d hd _ => (stable d hd k (by omega)).1,
         transfer hs fun d hd _ => (stable d hd k (by omega)).2.1,
         transfer hs fun d hd _ => (stable d hd k (by omega)).2.2⟩

/-- No choice of eventually constant column limits can recover 765. -/
theorem absent_from_columns (j r s : Nat)
    (h : ∃ n, ∀ k, n ≤ k → entry (row (3*k)) j r ∧ entry (row (3*k+1)) j s) :
    r ≠ 765 ∧ s ≠ 765 := by
  obtain ⟨n,t⟩ := h
  have e := t (n+765) (by omega)
  have a := eventually_absent 765 (by decide) gap765
  constructor
  · intro hr
    subst r
    exact a (3*(n+765)) (by omega) e.1.2.1
  · intro hs
    subst s
    exact a (3*(n+765)+1) (by omega) e.2.2.1

#print axioms stable
#print axioms missing
#print axioms sim_ok
#print axioms certificate
#print axioms masks
#print axioms gap765
#print axioms eventually_absent
#print axioms no_partition
#print axioms disjoint
#print axioms exclusion
#print axioms preserve
#print axioms infinite_gaps
#print axioms unbounded
#print axioms finite_check
#print axioms minimal
#print axioms unique_entry
#print axioms columns
#print axioms absent_from_columns

end Sigrist
