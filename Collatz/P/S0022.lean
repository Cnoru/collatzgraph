import Collatz.S.S0022
import Collatz.P.S0007
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
section
namespace Collatz.S0022Cutoff
open Collatz Finset Real Function Collatz.P.S0007Aux
local macro "o" : term => `(by omega)
local macro "bn" : term => `(by norm_num)
local macro "br" : term => `(by ring)
local macro "bp" : term => `(by positivity)
local macro "dk" : term => `(by decide +kernel)
local macro "bl" : term => `(Nat.le_of_ble_eq_true)
local macro "ml" : term => `(Nat.mul_le_mul_left)
local macro "mr" : term => `(Nat.mul_le_mul_right)
local macro "pr" : term => `(Nat.pow_le_pow_right)
local macro "m2" : term => `(Nat.mod_two_eq_zero_or_one)
local macro "nb" : term => `(Nat.ble)
local macro "ps" : term => `(pow_succ)
local macro "dm" : term => `(Nat.div_add_mod)
local macro "sc" : term => `(Nat.add_sub_cancel')
local macro "ld" : term => `(Nat.le_div_iff_mul_le)
local macro "mrp" : term => `(Nat.mul_lt_mul_of_pos_right)
local macro "tp" : term => `(Nat.two_pow_pos)
local macro "mc" : term => `(Nat.mul_comm)
local macro "ac" : term => `(Nat.add_comm)
local macro "ll" : term => `(mul_le_mul_of_nonneg_left)
local macro "dl" : term => `(div_le_div_of_nonneg_right)
local macro "ia" : term => `(iterate_add_apply)
local macro "la" : term => `(Nat.le_add_right)
local macro "sp" : term => `(Nat.sub_pos_of_lt)
local macro "ltm" : term => `(Nat.lt_of_mul_lt_mul_left)
local macro "ds" : tactic => `(tactic| dsimp only)
local macro "li" : tactic => `(tactic| linarith)
local macro "om" : tactic => `(tactic| omega)
local macro "rg" : tactic => `(tactic| ring)
local macro "pc" : tactic => `(tactic| push_cast)
local macro "ec" t:term : tactic => `(tactic| exact_mod_cast $t)
local macro "ex" t:term : tactic => `(tactic| exact $t)
abbrev O:=oddCount T
abbrev N8:=870000000
abbrev N9:=960000000
def R:ℕ→ℕ→ℕ
 | _,0=>0
 | n,j+1=>if T^[j] n%2=0 then R n j else 3*R n j+2^j
noncomputable abbrev rr (n j:ℕ):ℝ:=(R n j:ℝ)/3^O n j
theorem linear_formula (n j:ℕ):2^j*T^[j] n=3^O n j*n+R n j:=by
 induction j with
 | zero=>simp [O,oddCount,R]
 | succ j ih=>
  have hs:=iterate_succ_apply' T j n;simp only [O,oddCount,R];split_ifs with h
  · rw [h,Nat.add_zero,hs]
    calc 2^(j+1)*T (T^[j] n)=2^j*(2*T (T^[j] n)):=br
     _ =2^j*T^[j] n:=by rw [two_T_even h]
     _ =_:=ih
  · have ho:T^[j] n%2=1:=o;rw [ho,hs]
    calc 2^(j+1)*T (T^[j] n)=2^j*(2*T (T^[j] n)):=br
     _ =3*(2^j*T^[j] n)+2^j:=by rw [two_T_odd ho];rg
     _ =3^(O n j+1)*n+(3*R n j+2^j):=by rw [ih,ps];rg
lemma Oa (n j s:ℕ):O n (j+s)=O n j+O (T^[j] n) s:=by
 induction s with
 | zero=>simp [O,oddCount]
 | succ s ih=>rw [← Nat.add_assoc];simp only [O,oddCount] at ih ⊢;rw [ih,ac j s,ia];rg
lemma Ra (n j s:ℕ):R n (j+s)=3^O (T^[j] n) s*R n j+2^j*R (T^[j] n) s:=by
 induction s with
 | zero=>simp [O,oddCount,R]
 | succ s ih=>
  rw [← Nat.add_assoc];simp only [O,oddCount,R];simp only [O] at ih;rw [show T^[j+s] n=T^[s] (T^[j] n) by rw [ac,ia]];split_ifs with h
  · rw [h,Nat.add_zero];ex ih
  · have ho:T^[s] (T^[j] n)%2=1:=o;rw [ho,ih,ps,pow_add];rg
lemma ra (n j s:ℕ):rr n (j+s) - rr n j=2^j*(R (T^[j] n) s:ℝ)/3^(O n j+O (T^[j] n) s):=by
 unfold rr;rw [Oa,Ra];pc;have:(3:ℝ)^O n j≠0:=bp;have:(3:ℝ)^O (T^[j] n) s≠0:=bp;rw [pow_add];field_simp;rg
lemma re {n j:ℕ} (h:T^[j] n%2=0):rr n (j+1)=rr n j:=by have h1:=ra n j 1;simp [O,oddCount,R,h] at h1;li
lemma ro {n j:ℕ} (h:T^[j] n%2=1):rr n (j+1) - rr n j=2^j/3^(O n j+1):=by
 have h1:=ra n j 1;have a1:O (T^[j] n) 1=1:=by simp [O,oddCount,h]
 have r1:R (T^[j] n) 1=1:=by simp [R,h]
 rw [a1,r1] at h1;simpa using h1
lemma rm (n a b:ℕ) (h:a≤b):rr n a≤rr n b:=by
 have e:=ra n a (b - a);rw [sc h] at e;have:(0:ℝ)≤2^a*(R (T^[a] n) (b - a):ℝ)/3^(O n a+O (T^[a] n) (b - a)):=bp;li
lemma l2b:(6931471805599/10000000000000:ℝ)<log 2∧log 2<6931471805600/10000000000000:=by
 have h1:=sum_range_le_log_div (x:=1/3) bn bn 15;have h2:=log_div_le_sum_range_add (x:=1/3) bn bn 15;norm_num [sum_range_succ] at h1 h2;ex ⟨by li,by li⟩
lemma l3b:(10986122886681/10000000000000:ℝ)<log 3∧log 3<10986122886682/10000000000000:=by
 have h1:=sum_range_le_log_div (x:=1/2) bn bn 24;have h2:=log_div_le_sum_range_add (x:=1/2) bn bn 24;norm_num [sum_range_succ] at h1 h2;ex ⟨by li,by li⟩
lemma pwb (x m a:ℕ) (ha:m+a<x):(x+1)^(a+1)*m<x^(a+1)*(m+(a+1)):=by
 induction a with
 | zero=>simp only [zero_add,pow_one] at *;nlinarith
 | succ a ih=>
  have st:(m+(a+1))*(x+1)≤x*(m+(a+1+1)):=by nlinarith
  calc (x+1)^(a+1+1)*m=(x+1)^(a+1)*m*(x+1):=by rw [ps (x+1)];ac_rfl
   _ <x^(a+1)*(m+(a+1))*(x+1):=mrp (ih o) o
   _ =x^(a+1)*((m+(a+1))*(x+1)):=Nat.mul_assoc ..
   _ ≤x^(a+1)*(x*(m+(a+1+1))):=ml _ st
   _ =x^(a+1+1)*(m+(a+1+1)):=by rw [ps x (a+1),Nat.mul_assoc]
lemma egn {a k D:ℕ} (hD:0<D) (hg:(a:ℝ)/D≤k*log 2 - a*log 3):3^a*(D+a)≤2^k*D:=by
 have hDp:(0:ℝ)<D:=by ec hD
 have hs:(0:ℝ)<1+(a:ℝ)/D:=bp;have hl:log (1+(a:ℝ)/D)≤log ((2:ℝ)^k/3^a):=by rw [log_div bp bp,log_pow,log_pow];ex (log_le_sub_one_of_pos hs).trans (by linarith only [hg])
 have hsc:=mul_le_mul_of_nonneg_right ((le_div_iff₀ (bp:(0:ℝ)<3^a)).mp ((log_le_log_iff hs bp).mp hl)) hDp.le;have h1:(1+(a:ℝ)/D)*D=D+a:=by field_simp
 ec (show (3:ℝ)^a*(D+a)≤2^k*D by rw [← h1];linarith [show (3:ℝ)^a*((1+(a:ℝ)/D)*D)=(1+(a:ℝ)/D)*3^a*D from br])
lemma crb {n a k D:ℕ} (ha:0<a) (hf:2^k*n^a≤(3*n+1)^a) (hl:3^a*(D+a)≤2^k*D):3*n≤D+a:=by
 by_contra! hgt;obtain ⟨a',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (o:a≠0);apply (pwb (3*n) D a' o).not_ge
 calc (3*n)^(a'+1)*(D+(a'+1))=3^(a'+1)*(D+(a'+1))*n^(a'+1):=by rw [mul_pow];ac_rfl
  _ ≤2^k*D*n^(a'+1):=mr _ hl
  _ =2^k*n^(a'+1)*D:=by ac_rfl
  _ ≤(3*n+1)^(a'+1)*D:=mr _ hf
lemma Op {n k:ℕ} (hn:2≤n) (hc:3^O n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n):0<O n k∧2^k*n^O n k≤(3*n+1)^O n k:=by
 have hf:2^k*n^O n k≤(3*n+1)^O n k:=Collatz.P.S0007 n k o hnd;refine ⟨?_,hf⟩;by_contra h0;have ha0:O n k=0:=o;rw [ha0] at hf hc;simp only [pow_zero,mul_one] at hf hc;om
lemma lu {a k p q:ℕ} (hp:0<p) (hc:3^a<2^k) (hu:(q:ℝ)*log 2≤p*log 3):q*a<p*k:=by
 have hlog:(a:ℝ)*log 3<k*log 2:=by simpa only [log_pow] using log_lt_log bp ((by ec hc):(3:ℝ)^a<2^k)
 have h2p:0<log 2:=by linarith [l2b.1]
 have s1:=ll hu (Nat.cast_nonneg a);have s2:=mul_lt_mul_of_pos_left hlog ((by ec hp):(0:ℝ)<p)
 have h:(q:ℝ)*a<p*k:=lt_of_mul_lt_mul_right (by calc (q:ℝ)*a*log 2=a*(q*log 2):=br
  _ ≤a*(p*log 3):=s1
  _ =p*(a*log 3):=br
  _ <p*(k*log 2):=s2
  _ =p*k*log 2:=br) h2p.le
 ec h
lemma fy {a k a0 k0 p q:ℕ} (hqa:q*a<p*k) (hk:k<k0+q) (hdet:p*k0=q*a0+1):k0*a≤a0*k:=by
 by_contra! hr;set u:=p*k - q*a;set v:=k0*a - a0*k;have hu:=sp hqa;have hv:=sp hr;have hke:k=k0*u+q*v:=by
  dsimp [u,v];zify [hqa.le,hr.le]
  calc (k:ℤ)=((p:ℤ)*k0 - q*a0)*k:=by rw [show (p:ℤ)*k0=q*a0+1 by ec hdet];rg
   _ =_:=br
 have:k0*1+q*1≤k0*u+q*v:=Nat.add_le_add (ml k0 hu) (ml q hv);om
lemma cg {n a k a0 k0 D:ℕ} (hf:2^k*n^a≤(3*n+1)^a) (hc:3^a<2^k) (hka:k0*a≤a0*k) (ha:0<a) (ha0:0<a0) (hD:0<D) (hl:(a0:ℝ)/D≤k0*log 2 - a0*log 3):3*n≤D+k:=by
 have h2p:0<log 2:=by linarith [l2b.1]
 have s1:=ll hl (Nat.cast_nonneg a);have s2:=mul_le_mul_of_nonneg_right ((by ec hka):(k0:ℝ)*a≤a0*k) h2p.le
 have hgap:(a:ℝ)/D≤k*log 2 - a*log 3:=le_of_mul_le_mul_left (by
  calc (a0:ℝ)*(a/D)=a*(a0/D):=br
   _ ≤a*(k0*log 2 - a0*log 3):=s1
   _ =k0*a*log 2 - a0*(a*log 3):=br
   _ ≤a0*k*log 2 - a0*(a*log 3):=sub_le_sub_right s2 _
   _ =a0*(k*log 2 - a*log 3):=br) (by ec ha0)
 have hle:=crb ha hf (egn (a:=a) (k:=k) (D:=D) hD hgap);have hak:a≤k:=by by_contra! h;ex hc.not_ge ((pr (by decide:0<2) h.le).trans (Nat.pow_le_pow_left (by decide:2≤3) a))
 om
lemma cb {n k a0 k0 p q D:ℕ} (hn:2≤n) (hk:k<k0+q) (ha0:0<a0) (hp:0<p) (hD:0<D) (hdet:p*k0=q*a0+1) (hc:3^O n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n) (hu:(q:ℝ)*log 2≤p*log 3) (hl:(a0:ℝ)/D≤k0*log 2 - a0*log 3):3*n≤D+k:=by
 obtain ⟨hap,hf⟩:=Op hn hc hnd;ex cg hf hc (fy (lu hp hc hu) hk hdet) hap ha0 hD hl
lemma ftri (a k:ℕ) (hk:k≤100000) (hl:50508*a<31867*k):(a=47468∧k=75235)∨(a=63069∧k=99962)∨24727*a≤15601*k:=by
 have h75:75235*a≤47468*k:=fy hl o rfl;by_cases he:75235*a=47468*k
 · left;obtain ⟨m,rfl⟩:=(by decide:Nat.Coprime 75235 47468).dvd_of_dvd_mul_left ⟨a,he.symm⟩;have hm:m=1:=o;subst hm;om
 · by_cases h24:24727*a≤15601*k
   · ex Or.inr (Or.inr h24)
   · right;left;have h1:=Nat.lt_of_le_of_ne h75 he;have h2:=Nat.lt_of_not_ge h24;set u:=47468*k - 75235*a;set v:=24727*a - 15601*k;have hu:=sp h1;have hv:=sp h2;have hke:k=24727*u+75235*v:=by dsimp [u,v];zify [h1.le,h2.le];rg
     have hae:a=15601*u+47468*v:=by dsimp [u,v];zify [h1.le,h2.le];rg
     have hu1:u=1:=Nat.le_antisymm (Nat.lt_succ_iff.mp (by li)) hu;have hv1:v=1:=Nat.le_antisymm (Nat.lt_succ_iff.mp (by li)) hv;rw [hu1,hv1] at hke hae;ex ⟨hae,hke⟩
theorem force_75235 {n k:ℕ} (hn:780000000<n) (hk:k≤100000) (hc:3^O n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n):O n k=47468∧k=75235:=by
 set a:=O n k;obtain ⟨hap,hf⟩:=Op o hc hnd;have hl:50508*a<31867*k:=lu o hc (by pc;linarith [l2b.2,l3b.1])
 rcases ftri a k hk hl with h75|⟨ha9,hk9⟩|h24
 · ex h75
 · exfalso;have ha':(a:ℝ)=63069:=by ec ha9
   have hk':(k:ℝ)=99962:=by ec hk9
   have hle:=crb hap hf (egn (a:=a) (k:=k) (D:=2167000000) bn (by rw [ha',hk'];linarith [l2b.1,l3b.2]));om
 · exfalso;have:=cg (D:=858000000) hf hc h24 hap o o (by pc;linarith [l2b.1,l3b.2]);om
lemma nb_rem {n k:ℕ} (ha:O n k=47468) (hk:k=75235) (hnd:n≤T^[k] n):(47468:ℝ)*n≤4347000000*rr n k:=by
 set a:=O n k;set D:=4347000000;have ha':(a:ℝ)=47468:=by ec ha
 have hk':(k:ℝ)=75235:=by ec hk
 have hg:=egn (a:=a) (k:=k) (D:=D) o (by rw [ha',hk'];dsimp [D];linarith [l2b.1,l3b.2]);have hge:=(ml (2^k) hnd).trans (linear_formula n k).le;have h1:3^a*D*n+3^a*(a*n)≤3^a*D*n+D*R n k:=by
  calc 3^a*D*n+3^a*(a*n)=3^a*(D+a)*n:=br
   _ ≤2^k*D*n:=mr n hg
   _ ≤D*(3^a*n+R n k):=by rw [show 2^k*D*n=D*(2^k*n) from br];ex ml _ hge
   _ =_:=br
 have hm:(3:ℝ)^a*((a:ℝ)*n)≤D*R n k:=by ec (show 3^a*(a*n)≤D*R n k from o)
 unfold rr;rw [mul_div_assoc',le_div_iff₀ (bp:(0:ℝ)<3^a),← ha',mul_comm _ ((3:ℝ)^a)];dsimp [D] at hm;ex hm
def E (P D m:ℕ):ℕ:=(2*D*3^m/P).log2
noncomputable def hT (P D m:ℕ):ℝ:=(2:ℝ)^E P D m/(2*3^(m+1))
noncomputable abbrev H (P D a b:ℕ):ℝ:=∑ i ∈ range b,hT P D (a+i)
lemma En {P D m:ℕ} (hP:0<P) (hQ:P≤2*D):2*D*3^m/P≠0:=by
 have h2:P≤2*D*3^m:=hQ.trans (by simpa using ml (2*D) (Nat.one_le_pow m 3 o));have h3:1≤2*D*3^m/P:=(ld hP).mpr (by simpa using h2);om
lemma El {P D m:ℕ} (hP:0<P) (hQ:P≤2*D):P*2^E P D m≤2*D*3^m:=by rw [mc P];ex (ld hP).mp ((Nat.le_log2 (En hP hQ)).mp le_rfl)
lemma Et {P D m:ℕ} (hP:0<P):2*D*3^m<P*2^(E P D m+1):=by rw [mc P];ex (Nat.div_lt_iff_lt_mul hP).mp Nat.lt_log2_self
lemma lE {P D m d:ℕ} (hP:0<P) (hQ:P≤2*D) (h:P*2^d≤2*D*3^m):d≤E P D m:=(Nat.le_log2 (En hP hQ)).mpr ((ld hP).mpr (by rw [mc];ex h))
lemma Em {P D a b:ℕ} (hP:0<P) (hQ:P≤2*D) (h:a≤b):E P D a≤E P D b:=lE hP hQ ((El hP hQ).trans (ml _ (pr o h)))
lemma sH {P D m j:ℕ} (hP:0<P) (hQ:P≤2*D) (hq:P*2^j≤D*3^m):(2:ℝ)^j/3^(m+1)≤hT P D m:=by
 have hd:j+1≤E P D m:=lE hP hQ (by rw [ps];linarith [ml 2 hq])
 unfold hT;rw [show (2:ℝ)^j/3^(m+1)=2^(j+1)/(2*3^(m+1)) by rw [ps];field_simp;rg];ex dl (by ec pr (o:0<2) hd) bp
lemma mbt {a b:Bool} (h:(match a with | true=>b | false=>false)=true):a=true∧b=true:=by cases a <;> simp_all
def bS:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_,a=>a
 | r+1,u,p,q,a=>let np:=match nb (u*q) (128*(4*p)) with | true=>2*p | false=>4*p
   bS r u np (3*q) (3*a+np)
def bOk (t:ℕ):Bool:=nb (128*bS 52 (128+t+1) 1 3 1*10000) (2435*53*((128+t)*3^53))
def aB (f:ℕ→Bool):ℕ→Bool
 | 0=>true
 | t+1=>match f t with | true=>aB f t | false=>false
lemma aBs (f:ℕ→Bool):∀ n t,t<n→aB f n=true→f t=true
 | 0,_,ht,_=>o
 | n+1,t,ht,h=>by rw [aB] at h;have h':=mbt h;by_cases e:t=n
                  · subst e;ex h'.1
                  · ex aBs f n t o h'.2
lemma h_b53:aB bOk 128=true:=dk
lemma cBl {t:ℕ} (ht:t<128):128*bS 52 (128+t+1) 1 3 1*10000≤2435*53*((128+t)*3^53):=by have h:=aBs bOk 128 t ht h_b53;unfold bOk at h;ex bl h
lemma bBd (u:ℕ) (fd:ℕ→ℕ) (hf:∀ i,128*2^fd i<u*3^i):
    ∀ r k p a:ℕ,(∃ d,p=2^d)→u*3^k≤128*(2*p)→(∑ i ∈ range (k+1),(2:ℝ)^fd i/3^(i+1))≤a/3^(k+1)→
     (∑ i ∈ range (k+1+r),(2:ℝ)^fd i/3^(i+1))≤bS r u p (3^(k+1)) a/3^(k+1+r):=by
 intro r;induction r with
 | zero=>intro k p a _ _ ha;simpa [bS] using ha
 | succ r ih=>
  intro k p a ⟨d,hd⟩ hle ha;subst hd;rw [bS];set np:=match nb (u*3^(k+1)) (128*(4*2^d)) with | true=>2*2^d | false=>4*2^d with hnp
  have hnw:(∃ d',np=2^d')∧u*3^(k+1)≤128*(2*np):=by
   rw [hnp];cases hb:nb (u*3^(k+1)) (128*(4*2^d))
   · ds;ex ⟨⟨d+2,by rw [ps,ps];rg⟩,by rw [ps,show u*(3^k*3)=3*(u*3^k) from br,show 128*(2*(4*2^d))=3*(128*(2*2^d))+256*2^d from br];ex (ml 3 hle).trans (la _ _)⟩
   · ds;ex ⟨⟨d+1,by rw [ps];rg⟩,(bl hb).trans (le_of_eq br)⟩
  obtain ⟨⟨d',hd'⟩,hnl⟩:=hnw;have hfd:2^fd (k+1)≤np:=by
   have h1:=(hf (k+1)).trans_le (hnl.trans (le_of_eq (show 128*(2*np)=128*2^(d'+1) by rw [hd',ps];rg)))
   have h3:=(Nat.pow_lt_pow_iff_right (o:1<2)).mp (ltm h1);rw [hd'];ex pr o o
  have hst:(∑ i ∈ range (k+1+1),(2:ℝ)^fd i/3^(i+1))≤((3*a+np:ℕ):ℝ)/3^(k+1+1):=by
   rw [sum_range_succ];have h1:(a:ℝ)/3^(k+1)+np/3^(k+1+1)=((3*a+np:ℕ):ℝ)/3^(k+1+1):=by pc;rw [ps];have:(3:ℝ)^(k+1)≠0:=bp;field_simp;rg
   have h2:(2:ℝ)^fd (k+1)/3^(k+1+1)≤np/3^(k+1+1):=by gcongr;ec hfd
   li
  rw [show 3*3^(k+1)=3^(k+1+1) by rw [ps];rg,show k+1+(r+1)=k+1+1+r from o];ex ih (k+1) np (3*a+np) ⟨d',hd'⟩ hnl hst
lemma s53 {P D:ℕ} (hP:0<P) (hQ:P≤2*D) (m:ℕ):H P D m 53≤2435/10000*((D:ℝ)/P)*53:=by
 set f:=E P D m;set A:=2*D*3^m;set B:=P*2^f;have hBp:0<B:=Nat.mul_pos hP (tp f);have hBA:B≤A:=El hP hQ;have hAB:A<2*B:=by have h:=Et (P:=P) (D:=D) (m:=m) hP;rw [ps] at h;dsimp [A,B,f];have:P*(2^E P D m*2)=2*(P*2^E P D m):=br;li
 have hge:128≤128*A/B:=(ld hBp).mpr o;have hlt:128*A/B<256:=(Nat.div_lt_iff_lt_mul hBp).mpr o;set t:=128*A/B - 128;have h128:128+t=128*A/B:=o;have hlo:(128+t)*B≤128*A:=by rw [h128,mc];ex Nat.mul_div_le ..
 have hhi:128*A<(128+t+1)*B:=by have hr:=dm (128*A) B;have hm:=Nat.mod_lt (128*A) hBp;rw [← h128] at hr;have:(128+t+1)*B=B*(128+t)+B:=br;om
 let fd:ℕ→ℕ:=fun i=>E P D (m+i) - f;have hfb:∀ i,128*2^fd i<(128+t+1)*3^i:=fun i=>by
  have h3:P*2^E P D (m+i)=B*2^fd i:=by dsimp [B,fd];rw [mul_assoc,← pow_add,sc (Em hP hQ (la m i))]
  ex ltm <| by
   calc B*(128*2^fd i)=128*(P*2^E P D (m+i)):=by rw [h3];rg
    _ ≤128*(2*D*3^(m+i)):=ml 128 (El hP hQ)
    _ =128*A*3^i:=by dsimp [A];rw [pow_add];rg
    _ <(128+t+1)*B*3^i:=mrp hhi (Nat.pow_pos o)
    _ =B*((128+t+1)*3^i):=br
 have hsr:=bBd (128+t+1) fd hfb 52 0 1 1 ⟨0,rfl⟩ (by simp;om) (by simp [fd,f]);have hck0:=cBl (o:t<128);set s:=bS 52 (128+t+1) 1 3 1;set S:=∑ i ∈ range 53,(2:ℝ)^fd i/3^(i+1);have hfac:H P D m 53=(2:ℝ)^f/(2*3^m)*S:=by
  unfold H;rw [mul_sum];apply sum_congr rfl;intro i _;unfold hT;rw [show (2:ℝ)^E P D (m+i)=2^f*2^fd i by rw [← pow_add,sc (Em hP hQ (la m i))],show (3:ℝ)^(m+i+1)=3^m*3^(i+1) by rw [show m+i+1=m+(i+1) from o,pow_add]]
  have:(3:ℝ)^m≠0:=bp;have:(3:ℝ)^(i+1)≠0:=bp;field_simp
 have hpr:(2:ℝ)^f/(2*3^m)≤128/(128+(t:ℝ))*((D:ℝ)/P):=by
  have:(0:ℝ)<P:=by ec hP
  rw [div_mul_div_comm,div_le_div_iff₀ bp bp];ec (show 2^f*((128+t)*P)≤128*D*(2*3^m) by dsimp [A,B] at hlo;convert hlo using 1 <;> rg)
 have hck:128*(s:ℝ)*10000≤2435*53*((128+(t:ℝ))*3^53):=by ec hck0
 have hcd:128/(128+(t:ℝ))*((s:ℝ)/3^53)≤2435/10000*53:=by rw [div_mul_div_comm,div_le_iff₀ bp];li
 rw [hfac]
 calc (2:ℝ)^f/(2*3^m)*S≤128/(128+(t:ℝ))*((D:ℝ)/P)*(s/3^53):=mul_le_mul hpr hsr (sum_nonneg fun _ _=>bp) bp
  _ =(D:ℝ)/P*(128/(128+t)*(s/3^53)):=br
  _ ≤(D:ℝ)/P*(2435/10000*53):=by gcongr
  _ =2435/10000*(D/P)*53:=br
lemma s47 {P D:ℕ} (hP:0<P) (hQ:P≤2*D):H P D 0 47468≤2435/10000*((D:ℝ)/P)*47488:=by
 have hsub:H P D 0 47468≤H P D 0 (896*53):=sum_le_sum_of_subset_of_nonneg (fun _ hx=>by rw [mem_range] at hx ⊢;om) (fun _ _ _=>by unfold hT;positivity)
 have hblk:∀ B:ℕ,H P D 0 (B*53)≤2435/10000*((D:ℝ)/P)*((B*53:ℕ):ℝ):=by
  intro B;induction B with
  | zero=>simp [H]
  | succ B ih=>unfold H at ih ⊢;rw [Nat.succ_mul,sum_range_add];have hb:=s53 hP hQ (B*53);unfold H at hb;simp only [zero_add] at ih ⊢;push_cast at ih ⊢;rw [mul_add];li
 ex hsub.trans ((hblk 896).trans (le_of_eq (by pc;rg)))
def st2 (x:ℕ):ℕ:=match x%4 with | 0=>x/4 | 1=>3*(x/4)+1 | 2=>3*(x/4)+2 | _=>9*(x/4)+8
lemma st2e (x:ℕ):st2 x=T^[2] x:=by
 have h4:=(dm x 4).symm;have hr:=Nat.mod_lt x (o:0<4);rw [st2,show T^[2] x=T (T x) from rfl];generalize x/4=q at h4 ⊢;generalize x%4=r at h4 hr ⊢;subst h4;interval_cases r
 · show q=_;unfold T;split_ifs <;> om
 · show 3*q+1=_;unfold T;split_ifs <;> om
 · show 3*q+2=_;unfold T;split_ifs <;> om
 · show 9*q+8=_;unfold T;split_ifs <;> om
def dr2 (N:ℕ):ℕ→ℕ→Bool
 | 0,y=>nb (y+1) N
 | f+1,y=>match nb (y+1) N with | true=>true | false=>dr2 N f (st2 y)
lemma dr2s (N:ℕ):∀ f y:ℕ,dr2 N f y=true→∃ t≤2*f,T^[t] y<N:=by
 intro f;induction f with
 | zero=>intro y h;ex ⟨0,le_rfl,by have:=bl h;simpa using this⟩
 | succ f ih=>
  intro y h;rw [dr2] at h;cases hb:nb (y+1) N with
  | true=>ex ⟨0,Nat.zero_le _,by have:=bl hb;simpa using this⟩
  | false=>rw [hb] at h;dsimp at h;obtain ⟨t,ht,hl⟩:=ih (st2 y) h;ex ⟨t+2,o,by rwa [ia,← st2e]⟩
structure K where
 N:ℕ
 a:ℕ
 b:ℕ
 W:ℕ
 S:ℕ
 P:ℕ
 L:ℕ
 U:ℕ
def nv (k:K) (q v:ℕ):ℕ:=match nb (k.P*(4*v)) (2*k.L*q) with | true=>4*v | false=>2*v
def cL (k:K) (s x y p q:ℕ):Option Bool:=
 match nb k.W (2*p) with
 | false=>none
 | true=>
  let m:=match nb k.a x with | true=>0 | false=>(k.a - x+p - 1)/p
  let v:=x+m*p
  match nb k.b v with | true=>some true | false=>match nb k.b (v+p) with | true=>some (dr2 k.N ((k.S - s)/2) (y+m*q)) | false=>none
def cT (k:K):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool
 | 0,_,_,_,_,_,_,_,_=>false
 | f+1,s,c,x,y,p,q,A,v=>
  match nb (k.U*q) (100*p) with
  | true=>true
  | false=>match nb (2*c) A with
   | true=>true
   | false=>match cL k s x y p q with
    | some r=>r
    | none=>
     let w:=nv k q v;let nA:=3*A+w;let nc:=3*c+p;let np:=2*p;let nq:=3*q
     match Nat.beq (y%2) 0 with
     | true=>match cT k f (s+1) c x (y/2) np q A v with | true=>cT k f (s+1) nc (x+p) ((3*(y+q)+1)/2) np nq nA w | false=>false
     | false=>match cT k f (s+1) c (x+p) ((y+q)/2) np q A v with | true=>cT k f (s+1) nc x ((3*y+1)/2) np nq nA w | false=>false
lemma cLs {k:K} {s x y p q X:ℕ} (hp:p=2^s) (hq:q=3^O X s) (hx:X%p=x) (hy:p*y=q*x+R X s)
    (ha:k.a≤X) (hb:X<k.b) (hs:s≤k.S) (hnd:∀ t≤k.S,k.N≤T^[t] X) (hlf:cL k s x y p q=some true):False:=by
 have hpp:0<p:=by rw [hp];ex tp s
 rw [cL] at hlf;cases hW:nb k.W (2*p) with
 | false=>rw [hW] at hlf;simp at hlf
 | true=>
  rw [hW] at hlf;dsimp at hlf;set m:=match nb k.a x with | true=>0 | false=>(k.a - x+p - 1)/p with hm
  have hX:X=x+X/p*p:=by rw [← hx,mc,ac,dm]
  have hkl:m≤X/p:=by
   rw [hm];cases h1:nb k.a x with
   | true=>ex Nat.zero_le _
   | false=>
    ds;have hlt:x<k.a:=by by_contra hg;rw [Nat.ble_eq_true_of_le o] at h1;simp at h1
    have h2:(X/p+1)*p=X/p*p+p:=br;have h3:k.a - x+p - 1<(X/p+1)*p:=o;ex Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpp).mpr h3)
  have hfl:x+m*p≤X:=by rw [hX];ex Nat.add_le_add_left (mr p hkl) x
  cases hhi:nb k.b (x+m*p) with
  | true=>have:=bl hhi;om
  | false=>
   rw [hhi] at hlf;dsimp at hlf;cases hun:nb k.b (x+m*p+p) with
   | false=>rw [hun] at hlf;simp at hlf
   | true=>
    rw [hun] at hlf;dsimp at hlf;have hXh:=bl hun
    have hqk:X/p=m:=by have m1:(m+1)*p=m*p+p:=br;have:=Nat.lt_of_mul_lt_mul_right (show X/p*p<(m+1)*p from o);om
    have hTs:T^[s] X=y+m*q:=Nat.eq_of_mul_eq_mul_left hpp <| by
     calc p*T^[s] X=q*X+R X s:=by rw [hp,hq];ex linear_formula X s
      _ =q*x+R X s+p*(m*q):=by rw [hX,hqk];rg
      _ =p*(y+m*q):=by rw [← hy];rg
    obtain ⟨t,ht,hlt⟩:=dr2s k.N ((k.S - s)/2) (y+m*q) (Option.some.inj hlf);rw [← hTs,← ia] at hlt;ex (hnd (t+s) o).not_gt hlt
lemma p3o (r:ℕ):3^r%2=1:=by induction r with | zero=>decide | succ r ih=>rw [ps];om
lemma m2o {q p:ℕ} (hp:p%2=1):(q*p)%2=q%2:=by rw [Nat.mul_mod,hp,Nat.mul_one,Nat.mod_mod]
lemma m2m {X p:ℕ} (hp:0<p):X%(2*p)=X%p+p*(X/p%2):=by
 have h1:=dm X p;have h2:=dm (X/p) 2
 have h3:X=X%p+p*(X/p%2)+2*p*(X/p/2):=by calc X=p*(2*(X/p/2)+X/p%2)+X%p:=by rw [h2,h1]
                                               _ =_:=br
 have h4:=Nat.mod_lt X hp;have h5:X/p%2<2:=Nat.mod_lt _ o;have h6:p*(X/p%2)≤p:=(ml p (o:X/p%2≤1)).trans (by simp)
 conv_lhs=>rw [h3]
 rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt o]
lemma m2d {p Z:ℕ} (hZ:Z%2=0):2*p*(Z/2)=p*Z:=by have h2:2*(Z/2)=Z:=o;rw [show 2*p*(Z/2)=p*(2*(Z/2)) from br,h2]
lemma cTs {k:K} {j0 m0 X:ℕ} (hP:0<k.P) (hQ:k.P≤200) (hlo:k.L*2^j0≤100*3^m0) (hhi:100*3^m0<k.U*2^j0)
    (ha:k.a≤X) (hb:X<k.b) (hnd:∀ t≤k.S,k.N≤T^[t] X) (hfr:∀ t≤k.S,2^(j0+t)≤3^(m0+O X t)):
    ∀ f s c x y p q A v:ℕ,1≤s→s+f≤k.S→p=2^s→q=3^O X s→c=R X s→X%p=x→p*y=q*x+c→
     3*(k.P*v)≤2*k.L*q→(∃ d,v=2^d)→(A:ℝ)*2^j0/(2*3^(m0+O X s))≤H k.P 100 m0 (O X s)→cT k f s c x y p q A v=true→
     ∃ s',1≤s'∧s'≤k.S∧(2:ℝ)^j0*R X s'/3^(m0+O X s')≤H k.P 100 m0 (O X s'):=by
 intro f;induction f with
 | zero=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h;simp [cT] at h
 | succ f ih=>
  intro s c x y p q A v hs1 hsS hp hq hc hx hy hv ⟨d,hd⟩ hA hck;rw [cT] at hck
  cases hR1:nb (k.U*q) (100*p) with
  | true=>
   exfalso;have h1:k.U*3^O X s≤100*2^s:=by rw [← hp,← hq];ex bl hR1
   have hUp:0<k.U:=by by_contra h0;simp [show k.U=0 from o] at hhi
   have h3:=(mrp hhi (Nat.mul_pos hUp (Nat.pow_pos o))).trans_le (ml _ h1)
   have h4:k.U*2^j0*(100*2^s)≤100*3^m0*(k.U*3^O X s):=by convert ml (k.U*100) (hfr s o) using 1 <;> (rw [pow_add];rg)
   om
  | false=>
   rw [hR1] at hck;dsimp at hck;cases hR3:nb (2*c) A with
   | true=>
    refine ⟨s,hs1,o,le_trans ?_ hA⟩;have h2c:(2*c:ℝ)≤A:=by ec bl hR3
    rw [← hc,show (2:ℝ)^j0*c/3^(m0+O X s)=2*c*2^j0/(2*3^(m0+O X s)) by field_simp];gcongr
   | false=>
    rw [hR3] at hck;dsimp at hck;cases hL:cL k s x y p q with
    | some r=>rw [hL] at hck;cases r with | false=>simp at hck | true=>ex False.elim (cLs hp hq hx (hc ▸ hy) ha hb o hnd hL)
    | none=>
     rw [hL] at hck;dsimp at hck;have hpp:0<p:=by rw [hp];ex tp s
     have hTe:T^[s] X=y+X/p*q:=by
      have hX:X=x+X/p*p:=by rw [← hx,mc,ac,dm]
      ex Nat.eq_of_mul_eq_mul_left hpp <| by
       calc p*T^[s] X=q*X+c:=by rw [hp,hq,hc];ex linear_formula X s
        _ =q*x+c+p*(X/p*q):=by (conv_lhs=>rw [hX]);rg
        _ =p*(y+X/p*q):=by rw [← hy];rg
     have hTm:T^[s] X%2=(y%2+X/p%2)%2:=by rw [hTe,Nat.add_mod,m2o (hq ▸ p3o _)]
     set w:=nv k q v
     have hnw:(∃ d',w=2^d')∧k.P*w≤2*k.L*q:=by
      dsimp [w,nv];cases h1:nb (k.P*(4*v)) (2*k.L*q)
      · ds;ex ⟨⟨d+1,by rw [hd,ps];rg⟩,by have:k.P*(2*v)=2*(k.P*v):=br;om⟩
      · ds;ex ⟨⟨d+2,by rw [hd,ps,ps];rg⟩,bl h1⟩
     obtain ⟨⟨d',hd'⟩,hnl⟩:=hnw;have hn3:=(ml 3 hnl).trans (le_of_eq br:3*(2*k.L*q)≤2*k.L*(3*q))
     have hAo:((3*A+w:ℕ):ℝ)*2^j0/(2*3^(m0+(O X s+1)))≤H k.P 100 m0 (O X s+1):=by
      set M:=m0+O X s
      have hdl:j0+d'≤E k.P 100 M:=lE hP hQ <| by
       calc k.P*2^(j0+d')=2^j0*(k.P*w):=by rw [hd',pow_add];rg
        _ ≤2^j0*(2*k.L*q):=ml _ hnl
        _ =2*(k.L*2^j0)*3^O X s:=by rw [hq];rg
        _ ≤2*(100*3^m0)*3^O X s:=mr _ (ml _ hlo)
        _ =2*100*3^M:=by rw [pow_add];rg
      have ht:(w:ℝ)*2^j0/(2*3^(M+1))≤hT k.P 100 M:=by unfold hT;rw [show (w:ℝ)*2^j0=2^(j0+d') by rw [hd',pow_add];pc;rg];ex dl (by ec pr (o:0<2) hdl) bp
      unfold H at hA ⊢;rw [sum_range_succ,show m0+(O X s+1)=M+1 from o]
      calc ((3*A+w:ℕ):ℝ)*2^j0/(2*3^(M+1))=(A:ℝ)*2^j0/(2*3^M)+w*2^j0/(2*3^(M+1)):=by pc;rw [ps];have:(3:ℝ)^M≠0:=bp;field_simp
       _ ≤_:=add_le_add hA ht
     have hnp:2*p=2^(s+1):=by rw [hp,ps];rg
     have hnq:3*q=3^(O X s+1):=by rw [hq,ps];rg
     have hm0:X/p%2=0→X%(2*p)=x:=fun h=>by rw [← hx,m2m hpp,h];simp
     have hm1:X/p%2=1→X%(2*p)=x+p:=fun h=>by rw [← hx,m2m hpp,h];simp
     have goE (x' y') hx' hy' (hTs:T^[s] X%2=0):=
       have h1:O X (s+1)=O X s:=by simp [O,oddCount,hTs]
       ih (s+1) c x' y' (2*p) q A v o o hnp (by rw [h1,hq]) (by simp [R,hTs,hc]) hx' hy' hv ⟨d,hd⟩ (by rw [h1];ex hA)
     have goO (x' y') hx' hy' (hTs:T^[s] X%2=1):=
       have h1:O X (s+1)=O X s+1:=by simp [O,oddCount,hTs]
       ih (s+1) (3*c+p) x' y' (2*p) (3*q) (3*A+w) w o o hnp (by rw [h1,hnq]) (by simp [R,show T^[s] X%2≠0 from o,hc,hp]) hx' hy' hn3 ⟨d',hd'⟩ (by rw [h1];ex hAo)
     have hq1:q%2=1:=hq ▸ p3o _
     rcases m2 y with hy0|hy1
     · rw [show Nat.beq (y%2) 0=true by rw [hy0];rfl] at hck;dsimp at hck;obtain ⟨hL,hR⟩:=mbt hck
       rcases m2 (T^[s] X) with hTs|hTs
       · ex goE x (y/2) (hm0 o) (by rw [m2d o,hy]) hTs hL
       · ex goO (x+p) ((3*(y+q)+1)/2) (hm1 o) (by rw [m2d o,mul_add,mul_one,mul_left_comm,mul_add,hy];rg) hTs hR
     · rw [show Nat.beq (y%2) 0=false by rw [hy1];rfl] at hck;dsimp at hck;obtain ⟨hL,hR⟩:=mbt hck
       rcases m2 (T^[s] X) with hTs|hTs
       · ex goE (x+p) ((y+q)/2) (hm1 o) (by rw [m2d o,mul_add,hy];rg) hTs hL
       · ex goO x ((3*y+1)/2) (hm0 o) (by rw [m2d o,mul_add,mul_one,mul_left_comm,hy];rg) hTs hR
lemma cS {k:K} {f s c x y p q A v:ℕ} (b:Bool)
    (hL:cT k f (s+1) c (cond b x (x+p)) (cond b (y/2) ((y+q)/2)) (2*p) q A v=true)
    (hR:cT k f (s+1) (3*c+p) (cond b (x+p) x) (cond b ((3*(y+q)+1)/2) ((3*y+1)/2)) (2*p) (3*q) (3*A+nv k q v) (nv k q v)=true)
    (h1:nb (k.U*q) (100*p)=false:=by rfl) (h2:nb (2*c) A=false:=by rfl) (h3:cL k s x y p q=none:=by rfl) (hy:Nat.beq (y%2) 0=b:=by rfl):
    cT k (f+1) s c x y p q A v=true:=by
 rw [cT,h1];ds;rw [h2];ds;rw [h3];ds;rw [hy];cases b <;> (dsimp [cond] at hL hR ⊢;rw [hL];ex hR)
def mK (N0 N1 P L U S:ℕ):K:=let a:=L*N0/100;let b:=(U*(N1+15000)+99)/100;⟨N0,a,b,b - a,S,P,L,U⟩
def rA (N0 N1 P L U S f s c x y p q A v:ℕ):Bool:=cT (mK N0 N1 P L U S) f s c x y p q A v
def rB (N0 N1 P L U S:ℕ):Bool:=rA N0 N1 P L U S 30 1 1 1 2 2 3 1 1
abbrev r2 (L U:ℕ):=rA N8 N9 124 L U 240
lemma rBs {n N0 N1 P L U S j:ℕ} (hP:0<P) (hQ:P≤200) (hL:100≤L) (hS3:31≤S) (h0:N0≤n) (h1:n≤N1)
    (hrm:rr n j<15000) (ho:T^[j] n%2=1) (hlo:L*2^j≤100*3^O n j) (hhi:100*3^O n j<U*2^j)
    (hnd:∀ t≤S,N0≤T^[j+t] n) (hfr:∀ t≤S,2^(j+t)≤3^O n (j+t)) (hr:rB N0 N1 P L U S=true):
    ∃ s',1≤s'∧s'≤S∧rr n (j+s') - rr n j≤H P 100 (O n j) (O (T^[j] n) s'):=by
 set X:=T^[j] n;set m:=O n j;have hl0:=linear_formula n j
 have ha:L*N0/100≤X:=Nat.div_le_of_le_mul <| Nat.le_of_mul_le_mul_left (c:=2^j) (by
  calc 2^j*(L*N0)=L*2^j*N0:=br
   _ ≤100*3^m*n:=Nat.mul_le_mul hlo h0
   _ ≤100*(3^m*n+R n j):=by linarith [la (3^m*n) (R n j)]
   _ =2^j*(100*X):=by rw [← hl0];rg) (tp j)
 have hb:X<(U*(N1+15000)+99)/100:=by
  set M:=N1+15000;have hrn:R n j<15000*3^m:=by ec (div_lt_iff₀ (bp:(0:ℝ)<3^m)).mp hrm
  have hi:3^m*n+R n j<3^m*M:=by dsimp [M];rw [mul_add];linarith [ml (3^m) h1]
  have hlt:100*X<U*M:=ltm <| by
   calc 2^j*(100*X)=100*(3^m*n+R n j):=by rw [show 2^j*(100*X)=100*(2^j*X) from br,hl0]
    _ <100*(3^m*M):=Nat.mul_lt_mul_of_pos_left hi o
    _ <2^j*(U*M):=by convert mrp hhi (o:0<M) using 1 <;> rg
  ex (ld (o:0<100)).mpr o
 have hnd':∀ t≤S,N0≤T^[t] X:=fun t ht=>by have:=hnd t ht;rwa [ac,ia] at this
 have hfr':∀ t≤S,2^(j+t)≤3^(m+O X t):=fun t ht=>by have:=hfr t ht;rwa [Oa] at this
 have ha1:O X 1=1:=by simp [O,oddCount,ho]
 have hc1:R X 1=1:=by simp [R,ho]
 have hH1:(2:ℝ)^j/(2*3^(m+1))≤hT P 100 m:=by
  unfold hT;have h2j:2^j≤3^m:=by simpa [O,oddCount] using hfr' 0 (Nat.zero_le _)
  ex dl (by ec pr (o:0<2) (lE (D:=100) hP hQ ((mr (2^j) hQ).trans (ml 200 h2j)))) bp
 obtain ⟨s',h1,h2,hb⟩:=cTs (k:=mK N0 N1 P L U S) hP hQ hlo hhi ha hb hnd' hfr' 30 1 1 1 2 2 3 1 1 le_rfl (by dsimp [mK];om) rfl (by rw [ha1];rfl) hc1.symm ho bn (by dsimp [mK];om) ⟨0,rfl⟩ (by dsimp [mK];unfold H;rw [ha1];simpa using hH1) hr
 ex ⟨s',h1,h2,by rw [ra];ex hb⟩
lemma greedy {n k P D S:ℕ} (hP:0<P) (hQ:P≤2*D) (hf:∀ j<k,2^j≤3^O n j)
    (hl:∀ j,j+S<k→T^[j] n%2=1→D*3^O n j<P*2^j→∃ s',1≤s'∧s'≤S∧rr n (j+s') - rr n j≤H P D (O n j) (O (T^[j] n) s')):
    rr n k≤H P D 0 (O n k)+(S:ℝ)/3:=by
 have hm:∀ d j:ℕ,j≤k→k - j≤d→ rr n k - rr n j≤H P D (O n j) (O n k - O n j)+(S:ℝ)/3:=by
  intro d;induction d with
  | zero=>intro j hj h0;have e:j=k:=o;subst e;simp [H];positivity
  | succ d ih=>
   intro j hj hd;by_cases htl:k≤j+S
   · have hst:∀ t,j+t≤k→ rr n (j+t) - rr n j≤(t:ℝ)/3:=by
      intro t;induction t with
      | zero=>intro _;simp
      | succ t iht=>
       intro hjt;have iht':=iht o;rw [show j+(t+1)=j+t+1 from o]
       rcases m2 (T^[j+t] n) with he|ho
       · rw [re he];pc;li
       · have h1:=ro ho;have h2j:(2:ℝ)^(j+t)≤3^O n (j+t):=by ec hf (j+t) o
         have:(2:ℝ)^(j+t)/3^(O n (j+t)+1)≤1/3:=by rw [ps,div_le_div_iff₀ bp bn];li
         pc;li
     have hk':=hst (k - j) o;rw [sc hj] at hk'
     have hts:((k - j:ℕ):ℝ)/3≤S/3:=by gcongr;ec (show k - j≤S from o)
     have hnn:0≤H P D (O n j) (O n k - O n j):=sum_nonneg fun _ _=>by unfold hT;positivity
     li
   · have hsp (s') (hs':j+s'≤k):H P D (O n j) (O n k - O n j)=H P D (O n j) (O (T^[j] n) s')+H P D (O n (j+s')) (O n k - O n (j+s')):=by
      have hae:=Oa n j s';have hal:O n (j+s')≤O n k:=by have:=Oa n (j+s') (k - (j+s'));rw [sc hs'] at this;om
      unfold H;rw [show O n k - O n j=O (T^[j] n) s'+(O n k - O n (j+s')) from o,sum_range_add];congr 1;apply sum_congr rfl;intro i _;congr 1;om
     rcases m2 (T^[j] n) with he|ho
     · have ih':=ih (j+1) o o;have a1:O (T^[j] n) 1=0:=by simp [O,oddCount,he]
       rw [hsp 1 o,a1];unfold H at *;rw [sum_range_zero,zero_add];linarith [re he]
     · by_cases hh:P*2^j≤D*3^O n j
       · have ih':=ih (j+1) o o;have a1:O (T^[j] n) 1=1:=by simp [O,oddCount,ho]
         rw [hsp 1 o,a1];unfold H at *;rw [sum_range_one,add_zero];linarith [ro ho,sH hP hQ hh]
       · obtain ⟨s',_,_,hblk⟩:=hl j o ho o;have ih':=ih (j+s') o o;rw [hsp s' o];li
 simpa [rr,R,O,oddCount] using hm k 0 o o
lemma t1:rB N9 1060000000 112 100 112 212=true:=dk
lemma t00:r2 100 106 25 6 85 59 76 64 81 119 32=true:=dk
lemma t01:r2 100 106 25 6 287 27 107 64 243 485 128=true:=dk
lemma t02:r2 100 106 28 3 19 7 26 8 27 29 8=true:=dk
lemma t10:r2 106 112 25 6 85 59 76 64 81 119 32=true:=dk
lemma t11:r2 106 112 25 6 287 27 107 64 243 485 128=true:=dk
lemma t12:r2 106 112 28 3 19 7 26 8 27 29 8=true:=dk
lemma t2:rB N8 N9 124 112 118 240=true:=dk
lemma t3:rB N8 N9 124 118 124 240=true:=dk
lemma tb0:rB N8 N9 124 100 106 240=true:=by unfold rB rA;ex cS true rfl (cS true (cS true rfl (cS true rfl (cS false t00 t01))) t02)
lemma tb1:rB N8 N9 124 106 112 240=true:=by unfold rB rA;ex cS true rfl (cS true (cS true rfl (cS true rfl (cS false t10 t11))) t12)
lemma stg {n k N0 P S:ℕ} (hP:0<P) (hQ:P≤200) (ha:O n k=47468) (hk:k=75235) (hf:∀ j<k,2^j≤3^O n j) (hnd:∀ j≤k,n≤T^[j] n)
    (hr:(4347000000:ℝ)*(2435/10000*(100/(P:ℝ))*47488+S/3)<47468*N0)
    (hl:N0≤n→∀ j,j+S<k→T^[j] n%2=1→100*3^O n j<P*2^j→∃ s',1≤s'∧s'≤S∧rr n (j+s') - rr n j≤H P 100 (O n j) (O (T^[j] n) s')):n≤N0:=by
 by_contra! hg;have h1:=greedy (D:=100) hP hQ hf (hl hg.le);have h2:=s47 (P:=P) (D:=100) hP hQ;rw [← ha] at h2;push_cast at h2;have h3:=nb_rem ha hk (hnd k le_rfl);have h4:(N0:ℝ)<n:=by ec hg
 li
lemma mC (n:ℕ):∀ k,3^O n k<2^k→∃ k0≤k,3^O n k0<2^k0∧∀ j<k0,2^j≤3^O n j:=by
 intro k;induction k using Nat.strong_induction_on with
 | ind k ih=>
  intro h;by_cases hm:∀ j<k,2^j≤3^O n j
  · ex ⟨k,le_rfl,h,hm⟩
  · push Not at hm;obtain ⟨j,hjk,hj⟩:=hm;obtain ⟨k0,h0,h1,h2⟩:=ih j hjk hj;ex ⟨k0,h0.trans hjk.le,h1,h2⟩
theorem cutoff_870M (n k:ℕ) (_:2≤n) (hk:k≤100000) (hc:3^oddCount T n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n):n≤870000000:=by
 by_contra! h;obtain ⟨k0,hle,hcr,hf⟩:=mC n k hc;have hnd0:∀ j≤k0,n≤T^[j] n:=fun j hj=>hnd j (hj.trans hle)
 obtain ⟨ha,heq⟩:=force_75235 o (hle.trans hk) hcr hnd0
 have h1:=greedy (P:=1) (D:=1) (S:=0) o o hf (fun j hj _ hc=>by have:=hf j o;om)
 have h2:=s47 (P:=1) (D:=1) o o;rw [← ha] at h2;simp only [Nat.cast_zero,zero_div,add_zero] at h1;simp only [Nat.cast_one,div_one,mul_one] at h2
 have hn_b:=nb_rem ha heq (hnd0 k0 le_rfl);have h6:n≤1060000000:=by ec (show (n:ℝ)≤1060000000 by li)
 have hrl:∀ j≤k0,rr n j<15000:=fun j hj=>(rm n j k0 hj).trans_lt (by li)
 have h9:n≤N9:=stg (P:=112) (S:=212) o o ha heq hf hnd0 bn fun hlo j hj ho hlt=>by
  have:=hf j o;ex rBs (P:=112) (L:=100) (S:=212) o o o o hlo h6 (hrl j o) ho o hlt (fun t ht=>hlo.trans (hnd0 _ o)) (fun t ht=>hf _ o) t1
 have h8:n≤N8:=stg (P:=124) (S:=240) o o ha heq hf hnd0 bn fun hlo j hj ho hlt=>by
  have:=hf j o
  let bkt (L:ℕ) {U:ℕ} (hL:100≤L) (h1:L*2^j≤100*3^O n j) (h2:100*3^O n j<U*2^j):=
   rBs (P:=124) (S:=240) o o hL o hlo h9 (hrl j o) ho h1 h2 (fun t ht=>hlo.trans (hnd0 _ o)) (fun t ht=>hf _ o)
  ex if h1:100*3^O n j<106*2^j then bkt 100 o o h1 tb0 else if h2:100*3^O n j<112*2^j then bkt 106 o o h2 tb1
   else if h3:100*3^O n j<118*2^j then bkt 112 o o h3 t2 else bkt 118 o o hlt t3
 ex h.not_ge h8
theorem cutoff_400 (n k:ℕ) (hn:2≤n) (hk:k≤400) (hc:3^oddCount T n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n):n<30000:=by
 have:=cb (a0:=200) (k0:=317) (p:=53) (q:=84) (D:=38500) hn o o o o rfl hc hnd (by pc;linarith [l2b.2,l3b.1]) (by pc;linarith [l2b.1,l3b.2]);om
theorem cutoff_10000 (n k:ℕ) (hn:2≤n) (hk:k≤10000) (hc:3^oddCount T n k<2^k) (hnd:∀ j,j≤k→n≤T^[j] n):n<3650000:=by
 have:=cb (a0:=6291) (k0:=9971) (p:=665) (q:=1054) (D:=10000000) hn o o o o rfl hc hnd (by pc;linarith [l2b.2,l3b.1]) (by pc;linarith [l2b.1,l3b.2]);om
theorem drops_gt_870M (n k:ℕ) (hn:870000000<n) (hk:k≤100000) (hc:3^oddCount T n k<2^k):∃ j≤k,T^[j] n<n:=by
 by_contra hno;push Not at hno;have:=cutoff_870M n k o hk hc hno;om
theorem cutoff_870M_of_S0045 (n k:ℕ) (hn:2≤n) (hk:k≤100000) (hc:3^oddCount T n k<2^k) (hf:∀ j,j<k→2^j≤3^oddCount T n j) (hnd:n≤T^[k] n):n≤870000000:=by
 apply cutoff_870M n k hn hk hc;intro j hj;by_cases e:j=k
 · subst e;ex hnd
 · ex Nat.le_of_mul_le_mul_left (c:=2^j) ((mr n (hf j o)).trans ((la _ _).trans (linear_formula n j).symm.le)) (tp j)
theorem s0022_of_le_870M (hsmall:∀ n k:ℕ,2≤n→n≤870000000→k≤100000→3^oddCount T n k<2^k→∃ j,j≤k∧T^[j] n<n):Collatz.S.S0022:=by
 intro n k hn hk hc;by_cases h:870000000<n
 · ex drops_gt_870M n k h hk hc
 · ex hsmall n k hn o hk hc
end Collatz.S0022Cutoff
end
section
namespace Collatz.S0022Direct
open Collatz
open Nat (add sub mul div mod pow ble beq)
abbrev sr := Nat.shiftRight
abbrev sl := Nat.shiftLeft
local macro "dk" : tactic => `(tactic| decide +kernel)
local macro "om" : tactic => `(tactic| omega)
local macro "rg" : tactic => `(tactic| ring)
theorem bleT : ∀ {a b : ℕ}, ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _ | _+1, 0, h => by cases h | _+1, _+1, h => Nat.succ_le_succ (bleT h)
theorem bleF : ∀ {a b : ℕ}, ble a b = false → b < a
  | 0, 0, h => by cases h | 0, _+1, h => by cases h | _+1, 0, _ => Nat.zero_lt_succ _ | _+1, _+1, h => Nat.succ_lt_succ (bleF h)
theorem bleOfLe {a b : ℕ} (h : a ≤ b) : ble a b = true := by cases hb : ble a b with | true => rfl | false => have := bleF hb; om
theorem bleOfGt {a b : ℕ} (h : b < a) : ble a b = false := by cases hb : ble a b with | false => rfl | true => have := bleT hb; om
theorem natAddSubEq {A B C D : ℕ} (h1 : D ≤ A) (h2 : B + D = C) : A + B = C + (A - D) := by om
theorem beqT : ∀ {a b : ℕ}, beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _+1, h => by cases h | _+1, 0, h => by cases h | _+1, _+1, h => congrArg Nat.succ (beqT h)
theorem beqRefl : ∀ a : ℕ, beq a a = true | 0 => rfl | a+1 => beqRefl a
theorem beqNe {a b : ℕ} (h : beq a b = false) : a ≠ b := fun he => by rw [he, beqRefl] at h; cases h
theorem beqF {a b : ℕ} (h : a ≠ b) : beq a b = false := by cases hb : beq a b with | false => rfl | true => exact absurd (beqT hb) h
theorem nadd (a b : ℕ) : add a b = a + b := rfl
theorem nsub (a b : ℕ) : sub a b = a - b := rfl
theorem nmul (a b : ℕ) : mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : div a b = a / b := rfl
theorem nmod (a b : ℕ) : mod a b = a % b := rfl
theorem npow (a b : ℕ) : pow a b = a ^ b := rfl
theorem mod2One {x : ℕ} (h : beq (mod x 2) 0 = false) : x % 2 = 1 := by have := beqNe h; rw [nmod] at this; om
theorem nshr_eq (x k : ℕ) : sr x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
theorem nshl_eq (x k : ℕ) : sl x k = x * 2 ^ k := Nat.shiftLeft_eq x k
theorem divModPow (z a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (z / a) % b = (z % (a * b)) / a := by
  have h1 := Nat.div_add_mod z (a * b); have h2 := Nat.div_add_mod (z % (a * b)) a
  have hlt1 : (z % (a * b)) % a < a := Nat.mod_lt _ ha
  have hlt2 : (z % (a * b)) / a < b := Nat.div_lt_of_lt_mul (Nat.mod_lt z (Nat.mul_pos ha hb))
  have hdz : z / a = b * (z / (a * b)) + (z % (a * b)) / a := by
    have : z = a * (b * (z / (a * b)) + (z % (a * b)) / a) + (z % (a * b)) % a := by linarith
    calc z / a = ((z % (a * b)) % a + a * (b * (z / (a * b)) + (z % (a * b)) / a)) / a := by rw [Nat.add_comm]; exact congrArg (· / a) this
      _ = ((z % (a * b)) % a) / a + (b * (z / (a * b)) + (z % (a * b)) / a) := Nat.add_mul_div_left _ _ ha
      _ = b * (z / (a * b)) + (z % (a * b)) / a := by rw [Nat.div_eq_of_lt hlt1, Nat.zero_add]
  rw [hdz, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
theorem bitMod64 (w r : ℕ) (hr : r < 64) : ((w % 18446744073709551616) / 2 ^ r) % 2 = (w / 2 ^ r) % 2 := by
  have h64 : (18446744073709551616 : ℕ) = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, show r + (64 - r) = 64 by om]; decide
  have hdvd : 2 ∣ 2 ^ (64 - r) := ⟨2 ^ (63 - r), by rw [← pow_succ', show 63 - r + 1 = 64 - r by om]⟩
  rw [h64, ← divModPow w (2 ^ r) (2 ^ (64 - r)) (Nat.two_pow_pos r) (Nat.two_pow_pos _), Nat.mod_mod_of_dvd _ hdvd]
def stepY (y : ℕ) : ℕ := match beq (mod y 2) 0 with | true => div y 2 | false => div (add (mul 3 y) 1) 2
def stepA (y a : ℕ) : ℕ := match beq (mod y 2) 0 with | true => a | false => add a 1
theorem tTe {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by unfold T; split_ifs; om
theorem tTo {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by unfold T; split_ifs <;> om
theorem stepY_eq (y : ℕ) : stepY y = T y := by unfold stepY T; cases hp : beq (mod y 2) 0 with | true => have hm := beqT hp; rw [nmod] at hm; split_ifs; rfl; om | false => have hm := mod2One hp; split_ifs; om; rfl
theorem stepA_eq (y a : ℕ) : stepA y a = a + y % 2 := by unfold stepA; cases hp : beq (mod y 2) 0 with | true => have hm := beqT hp; rw [nmod] at hm; rw [hm, Nat.add_zero] | false => rw [mod2One hp]
theorem ocAdd (n K : ℕ) : ∀ t, oddCount T n (K + t) = oddCount T n K + oddCount T (T^[K] n) t
  | 0 => by simp [oddCount]
  | t+1 => by rw [← Nat.add_assoc]; simp only [oddCount]; rw [ocAdd n K t, Nat.add_comm K t, Function.iterate_add_apply]; rg
theorem ocLe (n : ℕ) : ∀ k, oddCount T n k ≤ k | 0 => by simp [oddCount] | k+1 => by simp only [oddCount]; have := ocLe n k; om
theorem T_aff1 (r q : ℕ) : T (r + 2 * q) = T r + 3 ^ (r % 2) * q ∧ (r + 2 * q) % 2 = r % 2 := by
  have hm : (r + 2 * q) % 2 = r % 2 := by om
  refine ⟨?_, hm⟩
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have := tTe h; have := tTe (hm.trans h); rw [h]; om
  · have := tTo h; have := tTo (hm.trans h); rw [h]; om
theorem T_aff : ∀ k r q : ℕ, T^[k] (r + 2 ^ k * q) = T^[k] r + 3 ^ oddCount T r k * q ∧ (∀ i ≤ k, oddCount T (r + 2 ^ k * q) i = oddCount T r i)
  | 0, r, q => ⟨by simp [oddCount], fun i hi => by have h0 : i = 0 := (by om); subst h0; rfl⟩
  | k+1, r, q => by
    rw [show r + 2 ^ (k + 1) * q = r + 2 ^ k * (2 * q) by rw [pow_succ]; rg]
    obtain ⟨hT, ho⟩ := T_aff k r (2 * q); have hs := T_aff1 (T^[k] r) (3 ^ oddCount T r k * q)
    have hT' : T^[k] (r + 2 ^ k * (2 * q)) = T^[k] r + 2 * (3 ^ oddCount T r k * q) := by rw [hT]; rg
    refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT', hs.1]; simp only [oddCount]; rw [pow_add]; rg, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact ho i (by om)
    · simp only [oddCount]; rw [ho k le_rfl, hT', hs.2]
theorem powOcLe (x : ℕ) : ∀ k, 3 ^ oddCount T x k * x ≤ 2 ^ k * T^[k] x
  | 0 => by simp [oddCount]
  | k+1 => by
    have ih := powOcLe x k; rw [Function.iterate_succ_apply']; simp only [oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
    · rw [h, Nat.add_zero]; have h2 := tTe h; calc 3 ^ oddCount T x k * x ≤ 2 ^ k * T^[k] x := ih
        _ = 2 ^ k * (2 * T (T^[k] x)) := by rw [h2]
        _ = 2 ^ (k + 1) * T (T^[k] x) := by rw [pow_succ]; rg
    · rw [h]; have h2 := tTo h
      have h3 : 3 * (2 ^ k * T^[k] x) ≤ 2 ^ k * (3 * T^[k] x + 1) := by rw [show 2 ^ k * (3 * T^[k] x + 1) = 3 * (2 ^ k * T^[k] x) + 2 ^ k by rg]; exact Nat.le_add_right _ _
      calc 3 ^ (oddCount T x k + 1) * x = 3 * (3 ^ oddCount T x k * x) := by rw [pow_succ]; rg
        _ ≤ 3 * (2 ^ k * T^[k] x) := Nat.mul_le_mul_left 3 ih
        _ ≤ 2 ^ k * (3 * T^[k] x + 1) := h3
        _ = 2 ^ (k + 1) * T (T^[k] x) := by rw [← h2, pow_succ]; rg
theorem powBnd (x m : ℕ) : ∀ a, m + a ≤ x → (x + 1) ^ a * m ≤ x ^ a * (m + a)
  | 0, _ => by simp
  | a+1, ha => by
    have ih := powBnd x m a (by om); have hs : (m + a) * (x + 1) ≤ x * (m + (a + 1)) := by nlinarith
    calc (x + 1) ^ (a + 1) * m = ((x + 1) ^ a * m) * (x + 1) := by rw [pow_succ]; rg
      _ ≤ (x ^ a * (m + a)) * (x + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ x ^ a * (x * (m + (a + 1))) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hs
      _ = x ^ (a + 1) * (m + (a + 1)) := by rw [pow_succ]; rg
theorem orbUpPow (n : ℕ) (hn : 0 < n) : ∀ k, (∀ j < k, n ≤ T^[j] n) → 2 ^ k * n ^ oddCount T n k * T^[k] n ≤ (3 * n + 1) ^ oddCount T n k * n
  | 0, _ => by simp [oddCount]
  | k+1, hnd => by
    have ih := orbUpPow n hn k (fun j hj => hnd j (by om)); have hge := hnd k (by om)
    rw [Function.iterate_succ_apply']; simp only [oddCount]; rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · rw [h, Nat.add_zero]; have h2 := tTe h; calc 2 ^ (k + 1) * n ^ oddCount T n k * T (T^[k] n) = 2 ^ k * n ^ oddCount T n k * (2 * T (T^[k] n)) := by rw [pow_succ]; rg
        _ = 2 ^ k * n ^ oddCount T n k * T^[k] n := by rw [h2]
        _ ≤ _ := ih
    · rw [h]; have h2 := tTo h; have hm : n * (3 * T^[k] n + 1) ≤ (3 * n + 1) * T^[k] n := by nlinarith
      calc 2 ^ (k + 1) * n ^ (oddCount T n k + 1) * T (T^[k] n) = 2 ^ k * n ^ oddCount T n k * (n * (2 * T (T^[k] n))) := by rw [pow_succ, pow_succ]; rg
        _ ≤ 2 ^ k * n ^ oddCount T n k * ((3 * n + 1) * T^[k] n) := by rw [h2]; exact Nat.mul_le_mul_left _ hm
        _ = (3 * n + 1) * (2 ^ k * n ^ oddCount T n k * T^[k] n) := by rg
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ oddCount T n k * n) := Nat.mul_le_mul_left _ ih
        _ = (3 * n + 1) ^ (oddCount T n k + 1) * n := by rw [pow_succ]; rg
theorem orbUpM {n d M : ℕ} (hn : 0 < n) (hM : M + oddCount T n d ≤ 3 * n) (hnd : ∀ j < d, n ≤ T^[j] n) : M * (2 ^ d * T^[d] n) ≤ (M + oddCount T n d) * (3 ^ oddCount T n d * n) := by
  set a := oddCount T n d; have h1 := orbUpPow n hn d hnd; have h2 := powBnd (3 * n) M a hM
  have ht : (M * (2 ^ d * T^[d] n)) * n ^ a ≤ ((M + a) * (3 ^ a * n)) * n ^ a := by
    calc _ = M * (2 ^ d * n ^ a * T^[d] n) := by rg
      _ ≤ M * ((3 * n + 1) ^ a * n) := Nat.mul_le_mul_left _ h1
      _ = ((3 * n + 1) ^ a * M) * n := by rg
      _ ≤ ((3 * n) ^ a * (M + a)) * n := Nat.mul_le_mul_right _ h2
      _ = _ := by rw [mul_pow]; rg
  exact Nat.le_of_mul_le_mul_right ht (Nat.pow_pos hn)
theorem p3_200_lt : 3 ^ 200 < 2 ^ 158 * 2 ^ 159 := by dk
theorem p2_316_lt : 2 ^ 158 * 2 ^ 158 < 3 ^ 200 := by dk
theorem dropC200 : 89255 ^ 200 < 89000 ^ 200 * 2 := by dk
theorem dropC317 : 89255 * 3 ^ 200 < 89000 * (2 ^ 158 * 2 ^ 159) := by dk
theorem coalC200 : 14001764 ^ 200 ≤ 13000000 ^ 200 * 2 ^ 22 := by dk
theorem p3_200_le : 3 ^ 200 ≤ 2 ^ 158 * 2 ^ 159 := Nat.le_of_lt p3_200_lt
theorem p2_316_le : 2 ^ 158 * 2 ^ 158 ≤ 3 ^ 200 := Nat.le_of_lt p2_316_lt
theorem dropRatio {d a : ℕ} (hd : 0 < d) (hd4 : d ≤ 405) (hs : 317 * a ≤ 200 * d) : 89255 * 3 ^ a < 89000 * 2 ^ d := by
  by_cases he : 317 * a = 200 * d
  · have : a = 200 ∧ d = 158 + 159 := by om
    rcases this with ⟨rfl, rfl⟩; rw [pow_add]; exact dropC317
  · have hlt : 317 * a + 1 ≤ 200 * d := by om
    have h2 : (89255 * 3 ^ a) ^ 200 < (89000 * 2 ^ d) ^ 200 := by
      calc (89255 * 3 ^ a) ^ 200 = 89255 ^ 200 * (3 ^ 200) ^ a := by rw [mul_pow, ← pow_mul, Nat.mul_comm a 200, pow_mul]
        _ ≤ 89255 ^ 200 * (2 ^ 158 * 2 ^ 159) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p3_200_le a)
        _ < (89000 ^ 200 * 2) * (2 ^ 158 * 2 ^ 159) ^ a := Nat.mul_lt_mul_of_pos_right dropC200 (by positivity)
        _ = 89000 ^ 200 * 2 ^ (317 * a + 1) := by simp only [← pow_mul, mul_assoc, ← pow_add, ← pow_succ']
        _ ≤ 89000 ^ 200 * 2 ^ (200 * d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by om) hlt)
        _ = (89000 * 2 ^ d) ^ 200 := by rw [mul_pow, ← pow_mul, Nat.mul_comm d 200]
    by_contra hge; have := Nat.pow_le_pow_left (by om : 89000 * 2 ^ d ≤ 89255 * 3 ^ a) 200; om
theorem dropOfS0 {n d : ℕ} (hn : 30000 < n) (hd : 0 < d) (hd4 : d ≤ 405) (hs : 317 * oddCount T n d ≤ 200 * d) : ∃ j ≤ d, T^[j] n < n := by
  by_contra hno; have hnd : ∀ j ≤ d, n ≤ T^[j] n := fun j hj => by by_contra hlt; exact hno ⟨j, hj, by om⟩
  have ha : oddCount T n d ≤ 255 := by om
  have hu := (orbUpM (M := 89000) (by om) (by om) (fun j hj => hnd j (by om))).trans (Nat.mul_le_mul_right _ (by om : 89000 + oddCount T n d ≤ 89255))
  have hr := Nat.mul_lt_mul_of_pos_right (dropRatio hd hd4 hs) (by om : 0 < n)
  have hg := Nat.mul_le_mul_left 89000 (Nat.mul_le_mul_left (2 ^ d) (hnd d le_rfl))
  simp only [← mul_assoc] at hu hg; om
theorem coalRatio {d a u v : ℕ} (hs : 317 * a + 200 * u + 22 ≤ 200 * d + 316 * v) : 14001764 * 2 ^ u * 3 ^ a ≤ 13000000 * 3 ^ v * 2 ^ d := by
  have h2 : (14001764 * 2 ^ u * 3 ^ a) ^ 200 ≤ (13000000 * 3 ^ v * 2 ^ d) ^ 200 := by
    calc (14001764 * 2 ^ u * 3 ^ a) ^ 200 = 14001764 ^ 200 * (2 ^ u) ^ 200 * (3 ^ 200) ^ a := by rw [mul_pow, mul_pow, show (3 ^ a) ^ 200 = (3 ^ 200) ^ a by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
      _ ≤ (13000000 ^ 200 * 2 ^ 22) * (2 ^ u) ^ 200 * (2 ^ 158 * 2 ^ 159) ^ a := Nat.mul_le_mul (Nat.mul_le_mul_right _ coalC200) (Nat.pow_le_pow_left p3_200_le a)
      _ = 13000000 ^ 200 * 2 ^ (317 * a + 200 * u + 22) := by simp only [← pow_mul, mul_assoc, ← pow_add]; congr 2; om
      _ ≤ 13000000 ^ 200 * 2 ^ (200 * d + 316 * v) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by om) hs)
      _ = 13000000 ^ 200 * (2 ^ 158 * 2 ^ 158) ^ v * (2 ^ d) ^ 200 := by simp only [← pow_mul, mul_assoc, ← pow_add]; congr 2; om
      _ ≤ 13000000 ^ 200 * (3 ^ 200) ^ v * (2 ^ d) ^ 200 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p2_316_le v))
      _ = (13000000 * 3 ^ v * 2 ^ d) ^ 200 := by rw [mul_pow, mul_pow, show (3 ^ v) ^ 200 = (3 ^ 200) ^ v by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
  by_contra hg; have := Nat.pow_lt_pow_left (by om : 13000000 * 3 ^ v * 2 ^ d < 14001764 * 2 ^ u * 3 ^ a) (by om : 200 ≠ 0); om
def DC (n : ℕ) : Prop := (∃ j ≤ 405, T^[j] n < n) ∨ (∃ d u m, d ≤ 126 ∧ 2 ≤ m ∧ 14 * m ≤ 13 * n ∧ T^[u] m = T^[d] n ∧ ∀ i ≤ u, 2 ^ i ≤ 3 ^ oddCount T m i)
def ruleL5 : List (ℕ×ℕ×ℕ×ℕ×ℕ) := [(1,1,2,3,94),(3,2,4,11,10),(2,2,8,7,210),(4,3,13,23,126),(4,3,20,27,126),(3,3,26,15,326),(6,4,10,71,42),(5,4,20,39,242),(5,4,40,47,242),(5,4,71,59,242),(6,4,76,123,42),(4,4,80,31,442),(7,5,76,167,158),(7,5,91,175,158),(6,5,107,91,358),(6,5,121,95,358),(7,5,137,199,158),(6,5,152,103,358),(7,5,175,219,158),(6,5,182,111,358),(7,5,236,251,158),(5,5,242,63,558)]
def ruleL8 : List (ℕ×ℕ×ℕ×ℕ×ℕ) := [(1,1,2,3,94),(3,2,4,11,10),(2,2,8,7,210),(4,3,13,23,126),(4,3,20,27,126),(3,3,26,15,326),(6,4,10,71,42),(5,4,20,39,242),(5,4,40,47,242),(5,4,71,59,242),(6,4,76,123,42),(4,4,80,31,442),(7,5,76,167,158),(7,5,91,175,158),(6,5,107,91,358),(6,5,121,95,358),(7,5,137,199,158),(6,5,152,103,358),(7,5,175,219,158),(6,5,182,111,358),(7,5,236,251,158),(5,5,242,63,558),(8,6,91,287,274),(9,6,103,583,74),(8,6,137,303,274),(7,6,161,155,474),(7,6,182,159,474),(8,6,206,327,274),(8,6,263,347,274),(8,6,319,367,274),(7,6,364,191,474),(9,6,433,815,74),(8,6,445,411,274),(8,6,479,423,274),(9,6,496,859,74),(7,6,593,231,474),(9,6,604,935,74),(7,6,638,239,474),(8,6,661,487,274),(8,6,719,507,274),(9,6,724,1019,74),(6,6,728,127,674),(10,7,103,1071,190),(9,7,121,539,390),(9,7,137,543,390),(10,7,155,1095,190),(9,7,206,559,390),(8,7,242,283,590),(10,7,334,1179,190),(9,7,395,603,390),(10,7,410,1215,190),(9,7,445,615,390),(9,7,479,623,390),(10,7,496,1255,190),(10,7,650,1327,190),(9,7,668,667,390),(9,7,719,679,390),(9,7,820,703,390),(8,7,890,359,590),(9,7,992,743,390),(9,7,1079,763,390),(8,7,1093,383,590),(10,7,1162,1567,190),(10,7,1291,1627,190),(10,7,1333,1647,190),(8,7,1367,415,590),(9,7,1403,839,390),(10,7,1453,1703,190),(10,7,1633,1787,190),(8,7,1640,447,590),(9,7,1777,927,390),(10,7,1795,1863,190),(10,7,1838,1883,190),(10,7,1982,1951,190),(10,7,2000,1959,190),(8,7,2051,495,590),(9,7,2119,1007,390),(10,7,2153,2031,190),(10,7,2180,2043,190),(7,7,2186,255,790),(11,8,91,2075,306),(11,8,103,2079,306),(11,8,155,2095,306),(12,8,167,4199,106),(10,8,182,1051,506),(12,8,205,4223,106),(10,8,206,1055,506),(11,8,233,2119,306),(12,8,308,4287,106),(11,8,334,2151,306),(11,8,410,2175,306),(12,8,488,4399,106),(10,8,593,1115,506),(10,8,668,1127,506),(10,8,719,1135,506),(10,8,820,1151,506),(12,8,1000,4719,106),(10,8,1079,1191,506),(12,8,1090,4775,106),(12,8,1225,4859,106),(11,8,1333,2463,306),(12,8,1379,4955,106),(12,8,1487,5023,106),(12,8,1615,5103,106),(10,8,1619,1275,506),(9,8,1640,639,706),(12,8,1757,5191,106),(11,8,1795,2607,306),(12,8,1820,5231,106),(10,8,1822,1307,506),(12,8,1891,5275,106),(11,8,1937,2651,306),(12,8,1948,5311,106),(11,8,2000,2671,306),(9,8,2051,671,706),(10,8,2105,1351,506),(12,8,2128,5423,106),(11,8,2153,2719,306),(11,8,2180,2727,306),(10,8,2308,1383,506),(12,8,2435,5615,106),(11,8,2450,2811,306),(12,8,2512,5663,106),(10,8,2666,1439,506),(11,8,2693,2887,306),(12,8,2711,5787,106),(12,8,2768,5823,106),(12,8,2845,5871,106),(12,8,3019,5979,106),(9,8,3077,751,706),(12,8,3127,6047,106),(12,8,3178,6079,106),(10,8,3179,1519,506),(11,8,3230,3055,306),(9,8,3280,767,706),(12,8,3326,6171,106),(12,8,3332,6175,106),(12,8,3358,6191,106),(12,8,3397,6215,106),(11,8,3577,3163,306),(10,8,3590,1583,506),(11,8,3640,3183,306),(9,8,3644,795,706),(11,8,3782,3227,306),(11,8,3820,3239,306),(11,8,3896,3263,306),(12,8,3947,6559,106),(11,8,4025,3303,306),(11,8,4090,3323,306),(12,8,4249,6747,106),(11,8,4256,3375,306),(10,8,4283,1691,506),(10,8,4306,1695,506),(11,8,4333,3399,306),(12,8,4357,6815,106),(10,8,4511,1727,506),(9,8,4616,871,706),(12,8,4627,6983,106),(10,8,4769,1767,506),(12,8,4781,7079,106),(10,8,4819,1775,506),(11,8,4870,3567,306),(12,8,4916,7163,106),(11,8,5024,3615,306),(12,8,5293,7399,106),(11,8,5422,3739,306),(11,8,5536,3775,306),(11,8,5665,3815,306),(11,8,5690,3823,306),(9,8,5741,959,706),(11,8,6038,3931,306),(12,8,6113,7911,106),(10,8,6151,1983,506),(11,8,6254,3999,306),(11,8,6281,4007,306),(11,8,6356,4031,306),(12,8,6421,8103,106),(12,8,6536,8175,106),(11,8,6551,4091,306),(12,8,6556,8187,106),(8,8,6560,511,906)]
def c243W := 0x22e000001782a0009e000003c8000005e1f80017800000d2000001780a0005e00000518000005e028001f800000d200000178f20005e00000348000005e028001780000146000001780a0016600000348000005e278001782a000d2000001780a0005e000006e8000005e0a8001f80000166000001787e0005e00000348000005e028002780000146000001780a0007e00000348000005e5980017800000d2000001780a0005e00000598000005e028003c800000d2000001787e0005e27800348000005e0280017800001ba000001789e0007e000003c8000005e1f80017800000d2000001780a0005e00000518000005e028001f800000d200000178f20005e00000348000005e028001780000146000001780a000f200000348000005e1f8001782a000d2000001780a0005e00000
def simFC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, a, p2, p3, y0, v => ble p2 p3 && beq x y0 && beq a v
  | k+1, x, a, p2, p3, y0, v =>
    match ble p2 p3 with
    | false => false
    | true => match beq (mod x 2) 0 with | true => simFC k (div x 2) a (mul 2 p2) p3 y0 v | false => simFC k (div (add (mul 3 x) 1) 2) (add a 1) (mul 2 p2) (mul 3 p3) y0 v
theorem simFC_ok : ∀ k x a p2 p3 y0 v, simFC k x a p2 p3 y0 v = true →
    ∀ x0 i0, T^[i0] x0 = x → oddCount T x0 i0 = a → p2 = 2 ^ i0 → p3 = 3 ^ a → T^[i0 + k] x0 = y0 ∧ oddCount T x0 (i0 + k) = v ∧ ∀ j, i0 ≤ j → j ≤ i0 + k → 2 ^ j ≤ 3 ^ oddCount T x0 j
  | 0, x, a, p2, p3, y0, v, h, x0, i0, hx, ha, hp2, hp3 => by
    simp only [simFC, Bool.and_eq_true] at h; have h1 := bleT h.1.1; rw [hp2, hp3] at h1
    exact ⟨by simpa [hx] using beqT h.1.2, by simpa [ha] using beqT h.2, fun j a1 a2 => by have hj : j = i0 := (by om); subst hj; rwa [ha]⟩
  | k+1, x, a, p2, p3, y0, v, h, x0, i0, hx, ha, hp2, hp3 => by
    unfold simFC at h
    cases hb : ble p2 p3 with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; have hle := bleT hb; rw [hp2, hp3] at hle; have hs : i0 + (k + 1) = (i0 + 1) + k := by om
      cases hp : beq (mod x 2) 0 with
      | true =>
        rw [hp] at h; have hm := beqT hp; rw [nmod] at hm
        obtain ⟨a1, a2, a3⟩ := simFC_ok k _ _ _ _ _ _ h x0 (i0 + 1) (by rw [Function.iterate_succ_apply', hx]; unfold T; split_ifs; rfl; om) (by simp only [oddCount]; rw [hx, hm, ha, Nat.add_zero]) (by rw [nmul, hp2, pow_succ]; rg) hp3
        refine ⟨hs ▸ a1, hs ▸ a2, fun j j1 j2 => ?_⟩; rcases Nat.eq_or_lt_of_le j1 with rfl | ht; exact ha ▸ hle; exact a3 j (by om) (by om)
      | false =>
        rw [hp] at h; have hm := mod2One hp
        obtain ⟨a1, a2, a3⟩ := simFC_ok k _ _ _ _ _ _ h x0 (i0 + 1) (by rw [Function.iterate_succ_apply', hx]; unfold T; split_ifs; om; rfl) (by simp only [oddCount]; rw [hx, hm, ha]) (by rw [nmul, hp2, pow_succ]; rg) (by rw [nmul, nadd, hp3, pow_succ]; rg)
        refine ⟨hs ▸ a1, hs ▸ a2, fun j j1 j2 => ?_⟩; rcases Nat.eq_or_lt_of_le j1 with rfl | ht; exact ha ▸ hle; exact a3 j (by om) (by om)
def chkR1 (r : ℕ×ℕ×ℕ×ℕ×ℕ) : Bool := let (u,v,yr,m0,sm) := r; let p3v := pow 3 v; let y0 := add yr p3v
  ble v 8 && ble (add (add sm (mul 200 u)) 22) (mul 316 v) && ble (mul p3v m0) (sl y0 u) && simFC u m0 0 1 1 y0 v
def chkRs : List (ℕ×ℕ×ℕ×ℕ×ℕ) → Bool | [] => true | r::rs => match chkR1 r with | false => false | true => chkRs rs
theorem rules5_ok : chkRs ruleL5 = true := by dk
theorem rules8_ok : chkRs ruleL8 = true := by dk
theorem rule1_ok {u v yr m0 sm n d : ℕ} (hr : chkR1 (u,v,yr,m0,sm) = true) (hn : 3650000 < n) (hd : d ≤ 126) (hy : T^[d] n % 3 ^ v = yr) (hs : 317 * oddCount T n d ≤ 200 * d + sm) : DC n := by
  by_cases hdr : ∃ j ≤ d, T^[j] n < n
  · rcases hdr with ⟨j, hj, hl⟩; exact Or.inl ⟨j, by om, hl⟩
  have hnd : ∀ j ≤ d, n ≤ T^[j] n := fun j hj => by by_contra hl; exact hdr ⟨j, hj, by om⟩
  simp only [chkR1, Bool.and_eq_true] at hr; have hv8 := bleT hr.1.1.1; have hsk := bleT hr.1.1.2; have hml := bleT hr.1.2; rw [npow, nmul, nshl_eq, nadd] at hml
  have hsim := hr.2; rw [npow, nadd] at hsim; obtain ⟨hTm0, hom0, hpr0⟩ := simFC_ok u m0 0 1 1 (yr + 3 ^ v) v hsim m0 0 rfl rfl rfl rfl; simp only [Nat.zero_add] at hTm0 hom0 hpr0
  have hyge : yr + 3 ^ v ≤ T^[d] n := by
    have : 3 ^ v ≤ 6561 := by interval_cases v <;> decide
    have : yr < 3 ^ v := by rw [← hy]; exact Nat.mod_lt _ (Nat.pow_pos (by om))
    have := hnd d le_rfl; om
  set t := (T^[d] n - (yr + 3 ^ v)) / 3 ^ v
  have htd : T^[d] n = (yr + 3 ^ v) + 3 ^ v * t := by
    have h1 := Nat.div_add_mod (T^[d] n) (3 ^ v); rw [hy] at h1
    have hge1 : 1 ≤ T^[d] n / 3 ^ v := by cases hq : T^[d] n / 3 ^ v with | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at h1; om | succ _ => exact Nat.succ_pos _
    have hsb : T^[d] n - (yr + 3 ^ v) = 3 ^ v * (T^[d] n / 3 ^ v - 1) := by have := Nat.mul_sub_left_distrib (3 ^ v) (T^[d] n / 3 ^ v) 1; om
    have hmod0 : (T^[d] n - (yr + 3 ^ v)) % 3 ^ v = 0 := by rw [hsb, Nat.mul_mod_right]
    have hdv := Nat.div_add_mod (T^[d] n - (yr + 3 ^ v)) (3 ^ v); rw [hmod0, Nat.add_zero] at hdv; change 3 ^ v * t = _ at hdv; om
  set m := m0 + 2 ^ u * t; obtain ⟨hTm, hom⟩ := T_aff u m0 t
  have hTeq : T^[u] m = T^[d] n := by rw [hTm, hTm0, hom0, htd]
  have hm2 : 2 ≤ m := by
    by_contra hm1; have hl2 : ∀ k x, x ≤ 2 → T^[k] x ≤ 2 := fun k => by induction k with | zero => exact fun _ h => h | succ k ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih (T x) (by interval_cases x <;> decide)
    have hb := hl2 u m (by om); rw [hTeq] at hb; have := hnd d le_rfl; om
  have hmm : 3 ^ v * m ≤ 2 ^ u * T^[d] n := by
    calc 3 ^ v * m = 3 ^ v * m0 + 3 ^ v * (2 ^ u * t) := by dsimp [m]; rg
      _ ≤ (yr + 3 ^ v) * 2 ^ u + 3 ^ v * (2 ^ u * t) := Nat.add_le_add_right hml _
      _ = 2 ^ u * T^[d] n := by rw [htd]; rg
  have ha126 : oddCount T n d ≤ 126 := (ocLe n d).trans hd
  have hup := (orbUpM (M := 1000000) (by om) (by om) (fun j hj => hnd j (by om))).trans (Nat.mul_le_mul_right _ (by om : 1000000 + oddCount T n d ≤ 1000126))
  rw [nadd, nadd, nmul, nmul] at hsk; have hrat := coalRatio (d := d) (a := oddCount T n d) (u := u) (v := v) (by om)
  have h1413 : 14 * m ≤ 13 * n := Nat.le_of_mul_le_mul_right (by
    calc (14 * m) * (1000000 * 3 ^ v * 2 ^ d) = 14 * 1000000 * 2 ^ d * (3 ^ v * m) := by rg
      _ ≤ 14 * 1000000 * 2 ^ d * (2 ^ u * T^[d] n) := Nat.mul_le_mul_left _ hmm
      _ = 14 * 2 ^ u * (1000000 * (2 ^ d * T^[d] n)) := by rg
      _ ≤ 14 * 2 ^ u * (1000126 * (3 ^ oddCount T n d * n)) := Nat.mul_le_mul_left _ hup
      _ = (14001764 * 2 ^ u * 3 ^ oddCount T n d) * n := by rg
      _ ≤ (13000000 * 3 ^ v * 2 ^ d) * n := Nat.mul_le_mul_right _ hrat
      _ = (13 * n) * (1000000 * 3 ^ v * 2 ^ d) := by rg) (by positivity)
  exact Or.inr ⟨d, u, m, hd, hm2, h1413, hTeq, fun i hi => by rw [hom i hi]; exact hpr0 i (Nat.zero_le _) hi⟩
def matchR (a y s : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ) → Bool
  | [] => false | (_,v,yr,_,sm)::rs => match ble v a with | false => false | true => match ble s sm with | false => matchR a y s rs | true => match beq (mod y (pow 3 v)) yr with | true => true | false => matchR a y s rs
theorem matchR_ok {a y s n d : ℕ} (hn : 3650000 < n) (hd : d ≤ 126) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ rs, chkRs rs = true → matchR a y s rs = true → a ≤ oddCount T n d → T^[d] n % 3 ^ a = y % 3 ^ a → DC n
  | [], _, hm, _, _ => by cases hm
  | (u,v,yr,m0,sm)::rs, hcr, hm, hal, hmod => by
    unfold chkRs at hcr
    cases h1 : chkR1 (u,v,yr,m0,sm) with
    | false => rw [h1] at hcr; cases hcr
    | true =>
      rw [h1] at hcr; unfold matchR at hm
      cases hv : ble v a with
      | false => rw [hv] at hm; cases hm
      | true =>
        rw [hv] at hm
        cases hsb : ble s sm with
        | false => rw [hsb] at hm; exact matchR_ok hn hd hs rs hcr hm hal hmod
        | true =>
          rw [hsb] at hm
          cases hym : beq (mod y (pow 3 v)) yr with
          | false => rw [hym] at hm; exact matchR_ok hn hd hs rs hcr hm hal hmod
          | true =>
            have hyy : y % 3 ^ v = yr := by have := beqT hym; rwa [nmod, npow] at this
            have hdvd : 3 ^ v ∣ 3 ^ a := Nat.pow_dvd_pow 3 (bleT hv)
            exact rule1_ok h1 hn hd (by rw [← Nat.mod_mod_of_dvd _ hdvd, hmod, Nat.mod_mod_of_dvd _ hdvd, hyy]) (by have := bleT hsb; om)
def chkC243 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true | rem+1, r, w => let sm := mod w 1024; match beq sm 0 with | true => chkC243 rem (add r 1) (sr w 10) | false => match matchR 5 r sm ruleL5 with | false => false | true => chkC243 rem (add r 1) (sr w 10)
theorem c243_ok : chkC243 243 0 c243W = true := by dk
theorem chkC243_sp : ∀ rem r w, chkC243 rem r w = true → ∀ j < rem, let sm := mod (sr w (mul 10 j)) 1024; sm = 0 ∨ matchR 5 (r + j) sm ruleL5 = true
  | 0, _, _, _, _, hj => by om
  | rem+1, r, w, h, j, hj => by
    unfold chkC243 at h; dsimp only at h
    cases j with
    | zero =>
      dsimp only; rw [show sr w (mul 10 0) = w by rw [nshr_eq, nmul]; simp, Nat.add_zero]
      cases h0 : beq (mod w 1024) 0 with
      | true => exact Or.inl (beqT h0)
      | false => rw [h0] at h; cases hm : matchR 5 r (mod w 1024) ruleL5 with | false => rw [hm] at h; cases h | true => exact Or.inr rfl
    | succ j' =>
      have htl : chkC243 rem (add r 1) (sr w 10) = true := by cases h0 : beq (mod w 1024) 0 with | true => rw [h0] at h; exact h | false => rw [h0] at h; cases hm : matchR 5 r (mod w 1024) ruleL5 with | false => rw [hm] at h; cases h | true => rw [hm] at h; exact h
      have ih := chkC243_sp rem (add r 1) (sr w 10) htl j' (by om)
      rw [show sr (sr w 10) (mul 10 j') = sr w (mul 10 (j' + 1)) by simp only [nshr_eq, nmul, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om, show add r 1 + j' = r + (j' + 1) by rw [nadd]; om] at ih; exact ih
def coalD (a y s : ℕ) : Bool := match ble 5 a with | true => ble s (mod (sr c243W (mul 10 (mod y 243))) 1024) | false => match ble s 442 with | false => false | true => matchR a y s ruleL5
theorem coalD_ok {a y s n d : ℕ} (hn : 3650000 < n) (hd : d ≤ 126) (hs0 : 0 < s) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hc : coalD a y s = true) (hal : a ≤ oddCount T n d) (hm : T^[d] n % 3 ^ a = y % 3 ^ a) : DC n := by
  unfold coalD at hc
  cases ha5 : ble 5 a with
  | false => rw [ha5] at hc; cases hb : ble s 442 with | false => rw [hb] at hc; cases hc | true => rw [hb] at hc; exact matchR_ok hn hd hs ruleL5 rules5_ok hc hal hm
  | true =>
    rw [ha5] at hc; have h5 := bleT ha5; have hsle := bleT hc
    change s ≤ mod (sr c243W (mul 10 (y % 243))) 1024 at hsle
    have hsp := chkC243_sp 243 0 c243W c243_ok (y % 243) (Nat.mod_lt y (by decide)); simp only [Nat.zero_add] at hsp
    rcases hsp with h0 | hmr
    · om
    have hdvd : 3 ^ 5 ∣ 3 ^ a := Nat.pow_dvd_pow 3 h5
    exact matchR_ok hn hd (by om) ruleL5 rules5_ok hmr (by om) (by rw [← Nat.mod_mod_of_dvd _ hdvd, hm, Nat.mod_mod_of_dvd _ hdvd, show (3:ℕ)^5 = 243 by decide, Nat.mod_mod])
def simT : ℕ → ℕ → ℕ → ℕ × ℕ | 0, y, a => (y, a) | k+1, y, a => match beq (mod y 2) 0 with | true => simT k (div y 2) a | false => simT k (div (add (mul 3 y) 1) 2) (add a 1)
theorem simT_eq : ∀ k y a, simT k y a = (T^[k] y, a + oddCount T y k)
  | 0, y, a => by simp [simT, oddCount]
  | k+1, y, a => by
    unfold simT; have hoc : oddCount T y (k + 1) = y % 2 + oddCount T (T y) k := by have h := ocAdd y 1 k; rw [Nat.add_comm 1 k] at h; rw [h]; change (0 + y % 2) + oddCount T (T y) k = _; om
    cases hp : beq (mod y 2) 0 with
    | true => dsimp only; have hm := beqT hp; rw [nmod] at hm; rw [simT_eq k, ← show T y = div y 2 by unfold T; split_ifs; rfl; om, ← Function.iterate_succ_apply T k y, hoc, hm]; simp
    | false => dsimp only; have hm := mod2One hp; rw [simT_eq k, ← show T y = div (add (mul 3 y) 1) 2 by unfold T; split_ifs; om; rfl, ← Function.iterate_succ_apply T k y, hoc, hm]; exact Prod.ext rfl (by rw [nadd]; om)
def matchRS (a y kc j : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ) → Bool
  | [] => false | (_,v,yr,_,sm)::rs => match ble v a with | false => false | true => match ble (add kc (mul 317 a)) (add sm (mul 200 j)) with | false => matchRS a y kc j rs | true => match beq (mod y (pow 3 v)) yr with | true => true | false => matchRS a y kc j rs
theorem matchRS_ok {n d j a y kc : ℕ} (hn : 3650000 < n) (hdj : d + j ≤ 126) (hs : 317 * oddCount T n d ≤ 200 * d + kc) (ha : oddCount T n (d + j) = oddCount T n d + a) (hmod : T^[d + j] n % 3 ^ a = y % 3 ^ a) :
    ∀ rs, chkRs rs = true → matchRS a y kc j rs = true → DC n
  | [], _, hm => by cases hm
  | (u,v,yr,m0,sm)::rs, hcr, hm => by
    unfold chkRs at hcr
    cases h1 : chkR1 (u,v,yr,m0,sm) with
    | false => rw [h1] at hcr; cases hcr
    | true =>
      rw [h1] at hcr; unfold matchRS at hm
      cases hv : ble v a with
      | false => rw [hv] at hm; cases hm
      | true =>
        rw [hv] at hm
        cases hsb : ble (add kc (mul 317 a)) (add sm (mul 200 j)) with
        | false => rw [hsb] at hm; exact matchRS_ok hn hdj hs ha hmod rs hcr hm
        | true =>
          rw [hsb] at hm
          cases hym : beq (mod y (pow 3 v)) yr with
          | false => rw [hym] at hm; exact matchRS_ok hn hdj hs ha hmod rs hcr hm
          | true =>
            have hyy : y % 3 ^ v = yr := by have := beqT hym; rwa [nmod, npow] at this
            have hdvd : 3 ^ v ∣ 3 ^ a := Nat.pow_dvd_pow 3 (bleT hv); have hle := bleT hsb; rw [nadd, nadd, nmul, nmul] at hle
            exact rule1_ok h1 hn hdj (by rw [← Nat.mod_mod_of_dvd _ hdvd, hmod, Nat.mod_mod_of_dvd _ hdvd, hyy]) (by rw [ha]; om)
def chkKS : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | rem+1, y, a, j, kc =>
    let y' := stepY y; let a' := stepA y a; let j' := add j 1
    match ble (add kc (mul 317 a')) (mul 200 j') with
    | true => true
    | false => match matchRS a' y' kc j' ruleL8 with | true => true | false => chkKS rem y' a' j' kc
theorem chkKS_ok {n d K u : ℕ} (hn : 3650000 < n) (hdK : d + K ≤ 126) (hu : T^[d] n % 2 ^ K = u) :
    ∀ rem y a j kc, j + rem = K → y = T^[j] u → a = oddCount T u j → 317 * oddCount T n d ≤ 200 * d + kc → chkKS rem y a j kc = true → DC n
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | rem+1, y, a, j, kc, hjr, hy, ha, hs, h => by
    have hsy : stepY y = T^[j + 1] u := by rw [stepY_eq, Function.iterate_succ_apply', hy]
    have hsa : stepA y a = oddCount T u (j + 1) := by rw [stepA_eq, ha, hy]; rfl
    unfold chkKS at h; dsimp only at h; rw [hsy, hsa] at h; set y' := T^[j + 1] u; set a' := oddCount T u (j + 1); set j' := add j 1; have hj' : j' = j + 1 := rfl; set qK := T^[d] n / 2 ^ K
    have hTd : T^[d] n = u + 2 ^ j' * (2 ^ rem * qK) := by
      have hd1 : 2 ^ K * qK + u = T^[d] n := by rw [← hu]; exact Nat.div_add_mod (T^[d] n) (2 ^ K)
      rw [← hd1, show 2 ^ K = 2 ^ j' * 2 ^ rem by rw [← pow_add]; congr 1; om]; rg
    obtain ⟨hTa, hoa⟩ := T_aff j' u (2 ^ rem * qK)
    have hTdj : T^[d + j'] n = y' + 3 ^ a' * (2 ^ rem * qK) := by dsimp only [y', a']; rw [Nat.add_comm d j', Function.iterate_add_apply, hTd, hTa, hj']
    have hmd : T^[d + j'] n % 3 ^ a' = y' % 3 ^ a' := by rw [hTdj, Nat.add_mul_mod_self_left]
    have hod : oddCount T n (d + j') = oddCount T n d + a' := by dsimp only [a']; rw [ocAdd n d j', hTd, hoa j' le_rfl, hj']
    cases hdr : ble (add kc (mul 317 a')) (mul 200 j') with
    | true => have hle := bleT hdr; rw [nadd, nmul, nmul] at hle; obtain ⟨j0, hj0, hlt⟩ := dropOfS0 (n := n) (d := d + j') (by om) (by om) (by om) (by rw [hod]; om); exact Or.inl ⟨j0, by om, hlt⟩
    | false => rw [hdr] at h; cases hmr : matchRS a' y' kc j' ruleL8 with | true => exact matchRS_ok hn (by om) hs hod hmd ruleL8 rules8_ok hmr | false => rw [hmr] at h; exact chkKS_ok hn hdK hu rem y' a' j' kc (by om) rfl rfl hs h
def t6W := 0xb631e54508284132034c4a80d311e08f008404205982cc0740422da828c1460a30e20044a1a011262822c11608b01500a82c80111e685100d606b1ae80880b6022029814c01200906a0350086009052029002401201580480d801202a002801400a009804c016000
def t8W := 0xcd042229c5b0c2d86167b03c941dca0f25076283b140a080504074a83a5403460504401b81310098804c415130068c538c01a314ab01290094804a400410020850ec01a313f309f9808e80474068a811d002e604740672833940104008206528329408680082128b0945802c60163020a0058c0808016305f2801c800e4007205e282f1407c80082334382d9416ca0b65059a8050c07680143057a82bd4028601430099804cc02660143053a80e1007080384052280084b62e00210efb02854142a0a1501aa00d50136a00212abb82614130a09850deb0044c0628011300818040c02260113017a00bd005e80113044a8225400a40052043280148316c0052015a00b10058802c400718038c0faa0021222b85b180f2a079503b280a102bcc028401320099001a600d3012a00950008400d309fb01ad40d6a06b5033a801080caa00421bd3802cc016600b30059802cc0bca004202da816d4014600a3083b0028c03a800a300e20071000220011079303c980a0a0011026281314034801a400418069008ea01a406730020c0106008300b20059000e6001105b302d9802880144009a00510070a0144050b0285800440022008a0045002280022044b0014c00a600530072000880f2c002201328035001a800d400218010c0168002202db00290014800a4079380048034a00120042002100024001200a28051400460012002a001500046002300220008c014a002300428004c0026001300120009000280000
def tk2W := 0x4100000108c800088530000190
def tk4W := 0x28200000d18c80041179004119000a18000010a4100898530010a58006980000210c800089e300089e30011104001111b00090a60000320
def tk8W := 0xcd0400044538c816c317916c3190167b0000792a4107728530792a5807628af07628c802823090282309074a904074a91b00d1bd00282320401b800026217702621790262190151303100d1bd114e305300d1bd114ab00002521cc02521e302521e300414980041498143b0a600d1be813f30ad13f30c8023a23f023a23f068a88d023a24100b9ae7023a25806728f906728f9004149900414990652904065291b021a1cc0041499128b0ae128b0c800b1a9400b1a94020a1c100b1aab020214c00b1aab05f280f00393c600393c600393c605e296e05e296e01f221f00414b0334380005b297505b297905b2990059a8e200a1b0701da1aa00a1b07057a8af057a8c800a1b0900a1b090099a890099a890099a8900a1b20053a86d01c21c101c21c101c21c105228840010d612d8b8530010d610efb000050a9cc050a9e3050a9e301aa29401aa29404da8a60010d612abb80004c297604c297904c29900deb0000089b5c018a1570089b5c0081a890081a890089b730089b73017a1ca017a1ca017a1cc0089b73044a8ae044a8c800294240029424043295700294240c5b0530029424015a14c0162236016223601622360071ae70071ae703ea8f90010d78222b8000b630c803ca97903ca99003b280f01422410af3053014225801321aa01321aa0069b090069b09012a14c012a14c00213d00069b2009fb000035a977035a979035a990033a83100213d1032a90100213d11bd38000059ae70059ae70059ae70059afe0059afe02f28a600213e802da8ad02da8c80051a890051a89083b0000051a8900ea1c10051a8900e214c00e214c0008d030008d030793104079311b02829cc0008d0302628ae02628c800d229400d22940041b5b00d22ab023a90200d22ab06730000041b5c0041b5c0041b5c00b216e00b216e0039a890008d0305b30ac05b30c800a223e00a223e009a14c00a224101c288400a2258050b0af050b0c800114240011424008a21f008a21f008a2360011424044b0000029ae70029ae70029ae700721aa001143b03cb053001143b013286d006a1cc006a1e3006a1e30021a940021a94005a1aa001143b02db000005217600521790052190079380000093c600d295700093c6004221f004221f00093c600093c600a290400a291b0011ae700093c6002a1aa002a1aa0011afe0011afe00221570011afe00528530011afe00428e20009a890009a890009a8900121c100121c1000a14c0000640
def chkT6W : ℕ → ℕ → ℕ → Bool | 0, _, _ => true | rem+1, u, w => let e := mod w 8192; let sm := simT 6 u 0; match beq (sr e 3) sm.1 && beq (mod e 8) sm.2 with | false => false | true => chkT6W rem (add u 1) (sr w 13)
theorem t6_ok : chkT6W 64 0 t6W = true := by dk
theorem chkT6W_sp : ∀ rem u w, chkT6W rem u w = true → ∀ j < rem, let e := mod (sr w (mul 13 j)) 8192; sr e 3 = T^[6] (u + j) ∧ mod e 8 = oddCount T (u + j) 6
  | 0, _, _, _, _, hj => by om
  | rem+1, u, w, h, j, hj => by
    unfold chkT6W at h; dsimp only at h; set e := mod w 8192
    cases hca : (beq (sr e 3) (simT 6 u 0).1 && beq (mod e 8) (simT 6 u 0).2) with
    | false => rw [hca] at h; cases h
    | true =>
      rw [hca] at h
      cases j with
      | zero => dsimp only; rw [show sr w (mul 13 0) = w by rw [nshr_eq, nmul]; simp, Nat.add_zero]; simp only [Bool.and_eq_true] at hca; have hsm := simT_eq 6 u 0; have hc := beqT hca.1; have ha := beqT hca.2; rw [hsm] at hc ha; dsimp only at hc ha; simp only [Nat.zero_add] at ha; exact ⟨hc, ha⟩
      | succ j' => have ih := chkT6W_sp rem (add u 1) (sr w 13) h j' (by om); rw [show sr (sr w 13) (mul 13 j') = sr w (mul 13 (j' + 1)) by simp only [nshr_eq, nmul, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om, show add u 1 + j' = u + (j' + 1) by rw [nadd]; om] at ih; exact ih
theorem t6_step {y : ℕ} : let e := mod (sr t6W (mul 13 (mod y 64))) 8192; let a := mod e 8; T^[6] y = pow 3 a * sr y 6 + sr e 3 ∧ oddCount T y 6 = a := by
  dsimp only; set u := mod y 64; have hu : u = y % 64 := rfl; have hq : sr y 6 = y / 64 := nshr_eq y 6
  have hsp := chkT6W_sp 64 0 t6W t6_ok u (by rw [hu]; exact Nat.mod_lt y (by decide)); simp only [Nat.zero_add] at hsp; obtain ⟨hc, ha⟩ := hsp
  obtain ⟨hTa, hoa⟩ := T_aff 6 u (y / 64); rw [← show y = u + 2 ^ 6 * (y / 64) by rw [hu]; exact (Nat.mod_add_div y 64).symm] at hTa hoa
  exact ⟨by rw [hTa, hq, ← hc, ← ha, npow]; rg, by rw [hoa 6 le_rfl, ← ha]⟩
def chkT8W : ℕ → ℕ → ℕ → Bool | 0, _, _ => true | rem+1, u, w => let e := mod w 131072; let sm := simT 8 u 0; match beq (sr e 4) sm.1 && beq (mod e 16) sm.2 with | false => false | true => chkT8W rem (add u 1) (sr w 17)
theorem t8_ok : chkT8W 256 0 t8W = true := by dk
theorem chkT8W_sp : ∀ rem u w, chkT8W rem u w = true → ∀ j < rem, let e := mod (sr w (mul 17 j)) 131072; sr e 4 = T^[8] (u + j) ∧ mod e 16 = oddCount T (u + j) 8
  | 0, _, _, _, _, hj => by om
  | rem+1, u, w, h, j, hj => by
    unfold chkT8W at h; dsimp only at h; set e := mod w 131072
    cases hca : (beq (sr e 4) (simT 8 u 0).1 && beq (mod e 16) (simT 8 u 0).2) with
    | false => rw [hca] at h; cases h
    | true =>
      rw [hca] at h
      cases j with
      | zero => dsimp only; rw [show sr w (mul 17 0) = w by rw [nshr_eq, nmul]; simp, Nat.add_zero]; simp only [Bool.and_eq_true] at hca; have hsm := simT_eq 8 u 0; have hc := beqT hca.1; have ha := beqT hca.2; rw [hsm] at hc ha; dsimp only at hc ha; simp only [Nat.zero_add] at ha; exact ⟨hc, ha⟩
      | succ j' => have ih := chkT8W_sp rem (add u 1) (sr w 17) h j' (by om); rw [show sr (sr w 17) (mul 17 j') = sr w (mul 17 (j' + 1)) by simp only [nshr_eq, nmul, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om, show add u 1 + j' = u + (j' + 1) by rw [nadd]; om] at ih; exact ih
theorem t8_step {y : ℕ} : let e := mod (sr t8W (mul 17 (mod y 256))) 131072; let a := mod e 16; T^[8] y = pow 3 a * sr y 8 + sr e 4 ∧ oddCount T y 8 = a := by
  dsimp only; set u := mod y 256; have hu : u = y % 256 := rfl; have hq : sr y 8 = y / 256 := nshr_eq y 8
  have hsp := chkT8W_sp 256 0 t8W t8_ok u (by rw [hu]; exact Nat.mod_lt y (by decide)); simp only [Nat.zero_add] at hsp; obtain ⟨hc, ha⟩ := hsp
  obtain ⟨hTa, hoa⟩ := T_aff 8 u (y / 256); rw [← show y = u + 2 ^ 8 * (y / 256) by rw [hu]; exact (Nat.mod_add_div y 256).symm] at hTa hoa
  exact ⟨by rw [hTa, hq, ← hc, ← ha, npow]; rg, by rw [hoa 8 le_rfl, ← ha]⟩
def chkTK (K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem+1, u, w =>
    let e := mod w 268435456; let k := mod e 2048; let a := mod (sr e 11) 16; let sm := simT K u 0
    match beq (sr e 15) sm.1 && beq a sm.2 && ble (mul 200 K) (add k (mul 317 a)) with
    | false => false
    | true => match beq k 0 with | true => chkTK K rem (add u 1) (sr w 28) | false => match chkKS K u 0 0 k with | false => false | true => chkTK K rem (add u 1) (sr w 28)
theorem tk2_ok : chkTK 2 4 0 tk2W = true := by dk
theorem tk4_ok : chkTK 4 16 0 tk4W = true := by dk
theorem tk8_ok : chkTK 8 256 0 tk8W = true := by dk
theorem chkTK_sp {K : ℕ} : ∀ rem u w, chkTK K rem u w = true → ∀ j < rem,
    let e := mod (sr w (mul 28 j)) 268435456; let k := mod e 2048; let a := mod (sr e 11) 16
    sr e 15 = T^[K] (u + j) ∧ a = oddCount T (u + j) K ∧ 200 * K ≤ k + 317 * a ∧ (k = 0 ∨ chkKS K (u + j) 0 0 k = true)
  | 0, _, _, _, _, hj => by om
  | rem+1, u, w, h, j, hj => by
    unfold chkTK at h; dsimp only at h; set e := mod w 268435456; set k := mod e 2048; set a := mod (sr e 11) 16
    cases hca : (beq (sr e 15) (simT K u 0).1 && beq a (simT K u 0).2 && ble (mul 200 K) (add k (mul 317 a))) with
    | false => rw [hca] at h; cases h
    | true =>
      rw [hca] at h
      cases j with
      | zero =>
        dsimp only; rw [show sr w (mul 28 0) = w by rw [nshr_eq, nmul]; simp, Nat.add_zero]; simp only [Bool.and_eq_true] at hca
        have hsm := simT_eq K u 0; have hc := beqT hca.1.1; have ha := beqT hca.1.2; have h200 := bleT hca.2; rw [nmul, nadd, nmul] at h200
        rw [hsm] at hc ha; dsimp only at hc ha; simp only [Nat.zero_add] at ha; refine ⟨hc, ha, h200, ?_⟩
        cases hk0 : beq k 0 with | true => exact Or.inl (beqT hk0) | false => rw [hk0] at h; cases hks : chkKS K u 0 0 k with | false => rw [hks] at h; cases h | true => exact Or.inr rfl
      | succ j' =>
        have htl : chkTK K rem (add u 1) (sr w 28) = true := by cases hk0 : beq k 0 with | true => rw [hk0] at h; exact h | false => rw [hk0] at h; cases hks : chkKS K u 0 0 k with | false => rw [hks] at h; cases h | true => rw [hks] at h; exact h
        have ih := chkTK_sp rem (add u 1) (sr w 28) htl j' (by om); rw [show sr (sr w 28) (mul 28 j') = sr w (mul 28 (j' + 1)) by simp only [nshr_eq, nmul, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om, show add u 1 + j' = u + (j' + 1) by rw [nadd]; om] at ih; exact ih
theorem tk_step {K W y : ℕ} (hW : chkTK K (2 ^ K) 0 W = true) :
    let e := mod (sr W (mul 28 (mod y (2 ^ K)))) 268435456; let k := mod e 2048; let a := mod (sr e 11) 16
    T^[K] y = pow 3 a * sr y K + sr e 15 ∧ oddCount T y K = a ∧ 200 * K ≤ k + 317 * a := by
  dsimp only; set u := mod y (2 ^ K); have hu : u = y % 2 ^ K := rfl; have hq : sr y K = y / 2 ^ K := nshr_eq y K
  have hsp := chkTK_sp (2 ^ K) 0 W hW u (by rw [hu]; exact Nat.mod_lt y (Nat.two_pow_pos K)); simp only [Nat.zero_add] at hsp; obtain ⟨hc, ha, h200, _⟩ := hsp
  obtain ⟨hTa, hoa⟩ := T_aff K u (y / 2 ^ K); rw [← show y = u + 2 ^ K * (y / 2 ^ K) by rw [hu]; exact (Nat.mod_add_div y (2 ^ K)).symm] at hTa hoa
  exact ⟨by rw [hTa, hq, ← hc, ← ha, npow]; rg, by rw [hoa K le_rfl, ← ha], h200⟩
theorem tk_kill {K W n d s : ℕ} (hW : chkTK K (2 ^ K) 0 W = true) (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + K ≤ 126)
    (hs : 317 * oddCount T n d ≤ 200 * d + s) (hk : s ≤ mod (mod (sr W (mul 28 (mod (T^[d] n) (2 ^ K)))) 268435456) 2048) : DC n := by
  set u := T^[d] n % 2 ^ K; change s ≤ mod (mod (sr W (mul 28 u)) 268435456) 2048 at hk
  have hsp := chkTK_sp (2 ^ K) 0 W hW u (Nat.mod_lt _ (Nat.two_pow_pos K)); simp only [Nat.zero_add] at hsp; obtain ⟨_, _, _, hks⟩ := hsp
  rcases hks with hk0 | hcks
  · obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := n) (d := d) (by om) hd0 (by om) (by om : 317 * oddCount T n d ≤ 200 * d); exact Or.inl ⟨j, by om, hlt⟩
  · exact chkKS_ok hn hd rfl K u 0 0 _ (Nat.zero_add K) rfl rfl (by om) hcks
def chkM12W (th : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem+1, u, w =>
    match beq (mod w 2) 1 with
    | false => chkM12W th rem (add u 1) (sr w 1)
    | true =>
      let e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456
      match ble th (mod e8 2048) with
      | true => chkM12W th rem (add u 1) (sr w 1)
      | false =>
        let a8 := mod (sr e8 11) 16; let y8 := add (mul (pow 3 a8) (sr u 8)) (sr e8 15); let e4 := mod (sr tk4W (mul 28 (mod y8 16))) 268435456
        match ble (add th (mul 317 a8)) (add (mod e4 2048) 1600) with | false => false | true => chkM12W th rem (add u 1) (sr w 1)
def chkM12B (th : ℕ) : ℕ → ℕ → ℕ → Bool | 0, _, _ => true | blk+1, u, w => match chkM12W th 64 u (mod w 18446744073709551616) with | false => false | true => chkM12B th blk (add u 64) (sr w 64)
theorem chkM12W_sp {th : ℕ} : ∀ rem u w, chkM12W th rem u w = true → ∀ j < rem, mod (sr w j) 2 = 1 →
    let uj := u + j; let e8 := mod (sr tk8W (mul 28 (mod uj 256))) 268435456; let a8 := mod (sr e8 11) 16
    let e4 := mod (sr tk4W (mul 28 (mod (add (mul (pow 3 a8) (sr uj 8)) (sr e8 15)) 16))) 268435456
    th ≤ mod e8 2048 ∨ th + 317 * a8 ≤ mod e4 2048 + 1600
  | 0, _, _, _, _, hj, _ => by om
  | rem+1, u, w, h, j, hj, hb => by
    unfold chkM12W at h; set e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456; set a8 := mod (sr e8 11) 16
    set e4 := mod (sr tk4W (mul 28 (mod (add (mul (pow 3 a8) (sr u 8)) (sr e8 15)) 16))) 268435456
    cases j with
    | zero =>
      rw [show sr w 0 = w by rw [nshr_eq]; simp] at hb; rw [Nat.add_zero]; rw [show beq (mod w 2) 1 = true by rw [hb]; rfl] at h; dsimp only at h
      cases h1 : ble th (mod e8 2048) with | true => exact Or.inl (bleT h1) | false => rw [h1] at h; dsimp only at h; cases h2 : ble (add th (mul 317 a8)) (add (mod e4 2048) 1600) with | false => rw [h2] at h; cases h | true => have := bleT h2; rw [nadd, nmul, nadd] at this; exact Or.inr this
    | succ j' =>
      have htl : chkM12W th rem (add u 1) (sr w 1) = true := by
        cases h0 : beq (mod w 2) 1 with
        | false => rw [h0] at h; exact h
        | true =>
          rw [h0] at h; dsimp only at h
          cases h1 : ble th (mod e8 2048) with | true => rw [h1] at h; exact h | false => rw [h1] at h; dsimp only at h; cases h2 : ble (add th (mul 317 a8)) (add (mod e4 2048) 1600) with | false => rw [h2] at h; cases h | true => rw [h2] at h; exact h
      have ih := chkM12W_sp rem (add u 1) (sr w 1) htl j' (by om) (by rw [show sr (sr w 1) j' = sr w (j' + 1) by simp only [nshr_eq, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om]; exact hb)
      rw [show add u 1 + j' = u + (j' + 1) by rw [nadd]; om] at ih; exact ih
theorem chkM12B_sp {th : ℕ} : ∀ blk u w, chkM12B th blk u w = true → ∀ j < 64 * blk, mod (sr w j) 2 = 1 →
    let uj := u + j; let e8 := mod (sr tk8W (mul 28 (mod uj 256))) 268435456; let a8 := mod (sr e8 11) 16
    let e4 := mod (sr tk4W (mul 28 (mod (add (mul (pow 3 a8) (sr uj 8)) (sr e8 15)) 16))) 268435456
    th ≤ mod e8 2048 ∨ th + 317 * a8 ≤ mod e4 2048 + 1600
  | 0, _, _, _, _, hj, _ => by om
  | blk+1, u, w, h, j, hj, hb => by
    unfold chkM12B at h
    cases hw : chkM12W th 64 u (mod w 18446744073709551616) with
    | false => rw [hw] at h; cases h
    | true =>
      rw [hw] at h; by_cases hj64 : j < 64
      · exact chkM12W_sp 64 u _ hw j hj64 (by rw [nmod, nshr_eq, nmod, bitMod64 w j hj64]; rw [nmod, nshr_eq] at hb; exact hb)
      · have ih := chkM12B_sp blk (add u 64) (sr w 64) h (j - 64) (by om) (by rw [show sr (sr w 64) (j - 64) = sr w j by simp only [nshr_eq, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; om]; exact hb)
        rw [show add u 64 + (j - 64) = u + j by rw [nadd]; om] at ih; exact ih
theorem m12_ok {n d s th m : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 12 ≤ 126) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hle : s ≤ th) (hm : chkM12B th 64 0 m = true) (hbit : mod (sr m (mod (T^[d] n) 4096)) 2 = 1) : DC n := by
  set y := T^[d] n; set u := y % 4096
  have hsp := chkM12B_sp 64 0 m hm u (by have := Nat.mod_lt y (by decide : 0 < 4096); om) hbit; simp only [Nat.zero_add] at hsp
  have huy : u % 256 = y % 256 := Nat.mod_mod_of_dvd y (by decide : 256 ∣ 4096)
  rcases hsp with h1 | h2
  · have h1' : s ≤ mod (mod (sr tk8W (mul 28 (mod y 256))) 268435456) 2048 := by have : mod u 256 = mod y 256 := huy; rw [← this]; exact hle.trans h1
    exact tk_kill (K := 8) tk8_ok hn hd0 (by om) hs h1'
  · have ht8 := tk_step (K := 8) (y := y) tk8_ok; dsimp only at ht8; rw [show mod u 256 = mod y 256 from huy] at h2
    set e8 := mod (sr tk8W (mul 28 (mod y 256))) 268435456; set a8 := mod (sr e8 11) 16; set c8 := sr e8 15
    have hT8 : T^[d + 8] n = pow 3 a8 * sr y 8 + c8 := by rw [Nat.add_comm d 8, Function.iterate_add_apply]; exact ht8.1
    have ho8 : oddCount T n (d + 8) = oddCount T n d + a8 := by rw [ocAdd n d 8, ht8.2.1]; rfl
    have hq16 : (y / 256) % 16 = u / 256 := divModPow y 256 16 (by decide) (by decide)
    have hm16 : T^[d + 8] n % 16 = (add (mul (pow 3 a8) (sr u 8)) c8) % 16 := by
      rw [hT8, nshr_eq y 8, nshr_eq u 8, nadd, nmul, show (2:ℕ)^8 = 256 by decide]
      have hu16 : (u / 256) % 16 = u / 256 := Nat.mod_eq_of_lt (by have := Nat.mod_lt y (by decide : 0 < 4096); om)
      rw [Nat.add_mod (pow 3 a8 * (y / 256)), Nat.add_mod (pow 3 a8 * (u / 256)), Nat.mul_mod (pow 3 a8) (y / 256), Nat.mul_mod (pow 3 a8) (u / 256), hq16, hu16]
    by_cases hdr : 317 * oddCount T n (d + 8) ≤ 200 * (d + 8)
    · obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := n) (d := d + 8) (by om) (by om) (by om) hdr; exact Or.inl ⟨j, by om, hlt⟩
    · have hk4 : s + 317 * a8 - 1600 ≤ mod (mod (sr tk4W (mul 28 (mod (T^[d + 8] n) 16))) 268435456) 2048 := by
        rw [show mod (T^[d + 8] n) 16 = mod (add (mul (pow 3 a8) (sr u 8)) c8) 16 from hm16]; om
      exact tk_kill (K := 4) (d := d + 8) (s := s + 317 * a8 - 1600) tk4_ok hn (by om) (by om) (by rw [ho8] at hdr ⊢; om) hk4
def m12_306 := 0x3533757d37333f7f7ffff57f77ff3dff35ff7d7df7f33f7f3f3fff7f77f3fdff37337d7d37ff3fff7f3f757f77ff3dfd3dff757ff7ff3d7f3d3f7dff77f3ff7f373f757d3ff33fff7f3f757d77ffffff3dff777f37f33d7f3d3f7dfff7f3fd7f35ff757d3f333f7f773f7d7d77fffdfd3dff757d37f3fd7f3f3f7dff77fffdff35ff757d37333f7f7ffffd7f7ffffdfd35ff7d7df7f3ff7f3d3f7d7f77fffd7f37f3757d37ff3fff77fff57d77ff3dfd3dff7d7f37f3ff7ffd3f7dff77f3ff7f3d3f757d3f3f3f7f77ff75fd77fffdff35fff77d37f33d7f3d3f7d7f77f3ff7f35f3757d37333f7f773f7d7d77ff3dff35ff777d37f3fd7f3f3f7d7f77fffdff3533757d3733ff7f7ffff57f77ff3dfd35ff7f7df7f33f7f3fff7d7f77f3fdff3733757d37ff3fff7f3f757f77ff3dfd3dff757ff7f33d7f3f3f7dff77f3ffff373f757d3ff33fff773f757f77fffdff3dff777ff7f33d7f3d3f7dff77f3fd7f37ff777d3ff33fff773f7d7d77fffdfd75ff757f37f3fd7f3f3f7d7f77fffdff35f375fd3f333f7f7ffffd7f77ff3dfd35ff7d7df7f3ff7f3d3f7d7f77fffd7f3733757df7ff3fff77fffd7d77ff3dfd3fff7d7f37f33fff3d3f7dff77ffff7f353f757f3f3f3f7f773ff57d77fffdff35ff7f7d3ff33f7f3d3f7d7f77f3ff7f35f3757d373f3f7f773f7d7d77ff3dff35ff777d37f3fd7f3f3f7d7f77ffffff
def m12_623 := 0x33050d02313d730f3f050d07f1358d00ff057d37313d7f003f7d7f0533f5730033757d37313573753f050d05ff3d7d08f3057d35f13d7f00317d8d7533357d003f050d37333771073f750d05fff58d3533057d37313d730831757f05f3357100f3750d02313f7f053f750d07f1357d0533057d35f1fd73353f7d0d05f33d730033057d02313d7105ff050d07ff350d003f057d37313d73003f757d7533f57f0533057d02333773073f050d05f1358d00f3057d35313d7f08317d0f7533357d0033750d37333d71073f050d07ff35fd0033077d35f13d733d3f750f05333d730033750d02313771053f750d75f1357d053f057d37f13d733731757d05f3fdfd0033050d02333d73053f050f07f1350d00ff757df7313d7f083f7d7d0533f5730233057d37f135f3053f050d05ff350d00f3057f35313d7f35317d0d75333d7d0033050d3f333771073f757d05ff358d053f057d35313d730831750f05f3f5710033750d02313f71053f7d0d07f1357d05f3057d35f13d7f353f750d05ff3d730033057d37313d71053f850d07f1350d003f0d7d37313f73003f757d7533f57f0033057d023f3573073f750d05f1358d05f3057d35313d7f08317d0f77f3377d0033750d37333571073f050d05ff35ff0033057d35f13d733d31750f05333d710033757d02313771053f750d05f1357d053f057d37f33d733531757d75f3fd71
def m12_940 := 0x2050d02310871000e050102c035010002057d00310873003f7501053100030002050d00313571000e050100c0350d0002057d35310001003105010533350d0002050d00333571000005010531350d0033057d0031000108317501053100710002050d003135710531050105f1350100020501003108713531050d053108710002050d02310071053f050d05313501000e057d003100030031050d0531c0710002050d02313571000005010000350d00c205013531000f00310501053335010002050d373100710000050105313501003305013531000300317501053335710002050d003100710531750100c0350105330501003108710031750d05f335010002050d02310071000e050100c035010033057d0031087300310501053100010002057d00313571000e05010000350d0002057d35313d7100310501753335010002050d00313571020e05010531358d003305010031000100317503053100710002750d003100710531050105f1357d0002050100f108710031050d053100710002050d02310071053f0501000035010002057d023100030031057d053100010002050d02313573053105010000350d000205013531000300310d0d053335010002050d0031007100000501053f3501003305013531000100317501053335710033050d003102710531050100c0350100330501353108710031750d05310001
def m12_1257 := 0x501000035010000007c00310001000000000531000100000000000035700000050100000001000000000031000100310501000000010000000c003100710000050105313501000000000031000100000000000000710000000c003100010000050100000001000205010031000100000000053100010000000002000070000005010000350100000000003100030031050105310001000000000000000000000501000000010000000000310001003105010002350100000000000000700000050100000001003305010031000100000000000000010000000c003100010000050100003501000205010031087100310501000000010000000000000000000e050100003501000000000031000100000000053100010000000000000070000005010000000d000205010031000100310501000000010000000c003100710000050100000001000000000031000100000000000000010000000c00310001053105010000000100020501003100010000000c0531000100000000000000000000050100003501000000000031000100310501053100010002050d0031000100000501000000010000000035310001003105010000000100000000000000700000050100000001000205010031000100007000053100010000000c003100010000050100c0350100020501003100010000000000000001
theorem m12_ok_306 : chkM12B 306 64 0 m12_306 = true := by dk
theorem m12_ok_623 : chkM12B 623 64 0 m12_623 = true := by dk
theorem m12_ok_940 : chkM12B 940 64 0 m12_940 = true := by dk
theorem m12_ok_1257 : chkM12B 1257 64 0 m12_1257 = true := by dk
def m12Th : ℕ → ℕ | 1 => 306 | 2 => 623 | 3 => 940 | 4 => 1257 | _ => 0
def m12W : ℕ → ℕ | 1 => m12_306 | 2 => m12_623 | 3 => m12_940 | 4 => m12_1257 | _ => 0
theorem m12_arr_ok {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 4) : chkM12B (m12Th i) 64 0 (m12W i) = true := by
  interval_cases i
  · exact m12_ok_306
  · exact m12_ok_623
  · exact m12_ok_940
  · exact m12_ok_1257
def chkLfP : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fl+1, y, s =>
    let e := mod (sr t8W (mul 17 (mod y 256))) 131072; let a := mod e 16; let sp := add s (mul 317 a)
    match ble sp 1600 with | true => true | false => chkLfP fl (add (mul (pow 3 a) (sr y 8)) (sr e 4)) (sub sp 1600)
theorem chkLfP_ok {n B : ℕ} (hn : 30000 < n) (hB : B ≤ 405) :
    ∀ fl y s d, 0 < d → d + 8 * fl ≤ B → chkLfP fl y s = true → T^[d] n = y → 317 * oddCount T n d ≤ 200 * d + s → ∃ j ≤ B, T^[j] n < n
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | fl+1, y, s, d, hd0, hfl, h, hTd, hs => by
    unfold chkLfP at h; dsimp only at h; have ht := t8_step (y := y); dsimp only at ht; obtain ⟨hT8, ho8⟩ := ht
    set e := mod (sr t8W (mul 17 (mod y 256))) 131072; set a := mod e 16
    have hTd' : T^[d + 8] n = add (mul (pow 3 a) (sr y 8)) (sr e 4) := by rw [Nat.add_comm d 8, Function.iterate_add_apply, hTd, hT8]; rfl
    have ho' : oddCount T n (d + 8) = oddCount T n d + a := by rw [ocAdd n d 8, hTd, ho8]
    cases hsp : ble (add s (mul 317 a)) 1600 with
    | true => have hl := bleT hsp; rw [nadd, nmul] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := n) (d := d + 8) hn (by om) (by om) (by rw [ho']; om); exact ⟨j, by om, hlt⟩
    | false => rw [hsp] at h; dsimp only at h; have hg := bleF hsp; rw [nadd, nmul] at hg; exact chkLfP_ok hn hB fl _ _ (d + 8) (by om) (by om) h hTd' (by rw [ho', nsub, nadd, nmul]; om)
def chkLfC (flp : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, y, s => chkLfP flp y s
  | fl+1, y, s =>
    let e := mod (sr tk8W (mul 28 (mod y 256))) 268435456
    match ble s (mod e 2048) with | true => true | false => let a := mod (sr e 11) 16; chkLfC flp fl (add (mul (pow 3 a) (sr y 8)) (sr e 15)) (sub (add s (mul 317 a)) 1600)
theorem chkLfC_ok {n flp : ℕ} (hn : 3650000 < n) : ∀ fl y s d, 0 < d → d + 8 * fl ≤ 126 → d + 8 * fl + 8 * flp ≤ 405 →
    chkLfC flp fl y s = true → T^[d] n = y → 317 * oddCount T n d ≤ 200 * d + s → DC n
  | 0, y, s, d, hd0, _, hfp, h, hTd, hs => Or.inl (chkLfP_ok (B := 405) (by om) le_rfl flp y s d hd0 (by om) h hTd hs)
  | fl+1, y, s, d, hd0, hfl, hfp, h, hTd, hs => by
    unfold chkLfC at h; dsimp only at h; set e := mod (sr tk8W (mul 28 (mod y 256))) 268435456
    cases hk : ble s (mod e 2048) with
    | true => exact tk_kill (K := 8) tk8_ok hn hd0 (by om) hs (by rw [hTd]; exact bleT hk)
    | false =>
      rw [hk] at h; dsimp only at h; have hgt := bleF hk; have ht := tk_step (K := 8) (y := y) tk8_ok; dsimp only at ht; obtain ⟨hT8, ho8, h200⟩ := ht
      set a := mod (sr e 11) 16; have h200' : 1600 ≤ mod e 2048 + 317 * a := h200
      have hTd' : T^[d + 8] n = add (mul (pow 3 a) (sr y 8)) (sr e 15) := by rw [Nat.add_comm d 8, Function.iterate_add_apply, hTd, hT8]; rfl
      have ho' : oddCount T n (d + 8) = oddCount T n d + a := by rw [ocAdd n d 8, hTd, ho8]; rfl
      exact chkLfC_ok hn fl _ _ (d + 8) (by om) (by om) (by om) h hTd' (by rw [ho', nsub, nadd, nmul]; om)
local macro "tk8S" y:ident s:ident next:term : term =>
  `(let e := mod (sr tk8W (mul 28 (mod $y 256))) 268435456; match ble $s (mod e 2048) with | true => true | false => let a := mod (sr e 11) 16; let $y := add (mul (pow 3 a) (sr $y 8)) (sr e 15); let $s := sub (add $s (mul 317 a)) 1600; $next)
abbrev CkOk (M : ℕ) (f : ℕ → ℕ → Bool) : Prop := ∀ {n d y s}, 3650000 < n → 0 < d → d + M ≤ 125 → f y s = true → T^[d] n = y → 317 * oddCount T n d ≤ 200 * d + s → DC n
def chkC0 (y s : ℕ) : Bool := chkLfP 35 y s
theorem chkC0_ok : CkOk 0 chkC0 := by intro n d y s hn hd0 hd h hTd hs; exact Or.inl (chkLfP_ok (B := 405) (by om) le_rfl 35 y s d hd0 (by om) h hTd hs)
theorem tk8S_ok {M : ℕ} {f : ℕ → ℕ → Bool} (hf : CkOk M f) : CkOk (M + 8) (fun y s => tk8S y s (f y s)) := by
  intro n d y s hn hd0 hd h hTd hs; dsimp only at h
  set e := mod (sr tk8W (mul 28 (mod y 256))) 268435456
  cases hk : ble s (mod e 2048) with
  | true => exact tk_kill (K := 8) tk8_ok hn hd0 (by om) hs (by rw [hTd]; exact bleT hk)
  | false =>
    rw [hk] at h; dsimp only at h; have hgt := bleF hk; have ht := tk_step (K := 8) (y := y) tk8_ok; dsimp only at ht; obtain ⟨hT8, ho8, h200⟩ := ht
    set a := mod (sr e 11) 16; have h200' : 1600 ≤ mod e 2048 + 317 * a := h200
    have hTd' : T^[d + 8] n = add (mul (pow 3 a) (sr y 8)) (sr e 15) := by rw [Nat.add_comm d 8, Function.iterate_add_apply, hTd, hT8]; rfl
    have ho' : oddCount T n (d + 8) = oddCount T n d + a := by rw [ocAdd n d 8, hTd, ho8]; rfl
    exact hf (d := d + 8) hn (by om) (by om) h hTd' (by rw [ho', nsub, nadd, nmul]; om)
def chkC1 (y s : ℕ) : Bool := tk8S y s (chkC0 y s)
theorem chkC1_ok : CkOk 8 chkC1 := tk8S_ok chkC0_ok
def chkC2 (y s : ℕ) : Bool := tk8S y s (chkC1 y s)
theorem chkC2_ok : CkOk 16 chkC2 := tk8S_ok chkC1_ok
def chkC3 (y s : ℕ) : Bool := tk8S y s (chkC2 y s)
theorem chkC3_ok : CkOk 24 chkC3 := tk8S_ok chkC2_ok
def chkC4 (y s : ℕ) : Bool := tk8S y s (chkC3 y s)
theorem chkC4_ok : CkOk 32 chkC4 := tk8S_ok chkC3_ok
def chkC5 (y s : ℕ) : Bool := tk8S y s (chkC4 y s)
theorem chkC5_ok : CkOk 40 chkC5 := tk8S_ok chkC4_ok
def chkC6 (y s : ℕ) : Bool := tk8S y s (chkC5 y s)
theorem chkC6_ok : CkOk 48 chkC6 := tk8S_ok chkC5_ok
def chkC7 (y s : ℕ) : Bool := tk8S y s (chkC6 y s)
theorem chkC7_ok : CkOk 56 chkC7 := tk8S_ok chkC6_ok
def chkC8 (y s : ℕ) : Bool := tk8S y s (chkC7 y s)
theorem chkC8_ok : CkOk 64 chkC8 := tk8S_ok chkC7_ok
def chkC9 (y s : ℕ) : Bool := tk8S y s (chkC8 y s)
theorem chkC9_ok : CkOk 72 chkC9 := tk8S_ok chkC8_ok
def chkC10 (y s : ℕ) : Bool := tk8S y s (chkC9 y s)
theorem chkC10_ok : CkOk 80 chkC10 := tk8S_ok chkC9_ok
def chkC11 (y s : ℕ) : Bool := tk8S y s (chkC10 y s)
theorem chkC11_ok : CkOk 88 chkC11 := tk8S_ok chkC10_ok
def chkC12 (y s : ℕ) : Bool := tk8S y s (chkC11 y s)
theorem chkC12_ok : CkOk 96 chkC12 := tk8S_ok chkC11_ok
def st12Lf (s y : ℕ) : Bool :=
  let e1 := mod (sr t6W (mul 13 (mod y 64))) 8192; let a1 := mod e1 8; let y1 := add (mul (pow 3 a1) (sr y 6)) (sr e1 3)
  let e2 := mod (sr t6W (mul 13 (mod y1 64))) 8192; let a2 := mod e2 8; let sp := add s (mul 317 (add a1 a2))
  match ble sp 2400 with | true => true | false => chkC10 (add (mul (pow 3 a2) (sr y1 6)) (sr e2 3)) (sub sp 2400)
theorem st12Lf_ok {n s y d : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 92 ≤ 125) (h : st12Lf s y = true) (hTd : T^[d] n = y) (hs : 317 * oddCount T n d ≤ 200 * d + s) : DC n := by
  unfold st12Lf at h; dsimp only at h; have ht1 := t6_step (y := y); dsimp only at ht1; obtain ⟨hT1, ho1⟩ := ht1
  set e1 := mod (sr t6W (mul 13 (mod y 64))) 8192; set a1 := mod e1 8; set y1 := add (mul (pow 3 a1) (sr y 6)) (sr e1 3)
  have hTd1 : T^[d + 6] n = y1 := by rw [Nat.add_comm d 6, Function.iterate_add_apply, hTd, hT1]; rfl
  have ho1' : oddCount T n (d + 6) = oddCount T n d + a1 := by rw [ocAdd n d 6, hTd, ho1]
  have ht2 := t6_step (y := y1); dsimp only at ht2; obtain ⟨hT2, ho2⟩ := ht2
  set e2 := mod (sr t6W (mul 13 (mod y1 64))) 8192; set a2 := mod e2 8; set y2 := add (mul (pow 3 a2) (sr y1 6)) (sr e2 3)
  have hTd2 : T^[d + 12] n = y2 := by rw [show d + 12 = 6 + (d + 6) by om, Function.iterate_add_apply, hTd1, hT2]; rfl
  have ho2' : oddCount T n (d + 12) = oddCount T n d + (a1 + a2) := by rw [show d + 12 = (d + 6) + 6 by om, ocAdd n (d + 6) 6, ho1', hTd1, ho2]; om
  cases hsp : ble (add s (mul 317 (add a1 a2))) 2400 with
  | true => have hl := bleT hsp; rw [nadd, nmul, nadd] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := n) (d := d + 12) (by om) (by om) (by om) (by rw [ho2']; om); exact Or.inl ⟨j, by om, hlt⟩
  | false => rw [hsp] at h; dsimp only at h; have hg := bleF hsp; rw [nadd, nmul, nadd] at hg; exact chkC10_ok hn (by om) (by om) h hTd2 (by rw [ho2', nsub, nadd, nmul, nadd]; om)
inductive VTree where
  | L24 (mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 : ℕ) | Ls (mn mx v0 : ℕ) (ds : List ℕ) | N (mn mx mid : ℕ) (l r : VTree)
def vtMin : VTree → ℕ | .L24 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => a | .Ls a _ _ _ => a | .N a _ _ _ _ => a
def vtMax : VTree → ℕ | .L24 _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b | .Ls _ b _ _ => b | .N _ b _ _ _ => b
def InVS (V : ℕ) : ℕ → List ℕ → Prop | v0, [] => V = v0 | v0, d :: ds => V = v0 ∨ (v0 ≤ V ∧ InVS V (v0 + d) ds)
def InVT (V ui : ℕ) : VTree → Prop
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => mn ≤ ui ∧ ui ≤ mx ∧ InVS V v0 [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
  | .Ls mn mx v0 ds => mn ≤ ui ∧ ui ≤ mx ∧ InVS V v0 ds
  | .N mn mx mid l r => mn ≤ ui ∧ ui ≤ mx ∧ ((ui ≤ mid ∧ InVT V ui l) ∨ (mid < ui ∧ InVT V ui r))
local macro "m1S" s:ident m:ident y:ident next:term : term =>
  `(match (match beq (mod (sr $m (mod $y 4096)) 2) 1 with | true => true | false => st12Lf $s $y) with | false => false | true => $next)
local macro "m1L" s:ident m:ident y:ident : term =>
  `(match beq (mod (sr $m (mod $y 4096)) 2) 1 with | true => true | false => st12Lf $s $y)
local macro "m0S" s:ident y:ident next:term : term => `(match chkC12 $y $s with | false => false | true => $next)
local macro "m1SM" D:ident s:ident m:ident v:ident next:term : term =>
  `(let y := sub $v $D; match (match beq (mod (sr $m (mod y 4096)) 2) 1 with | true => true | false => st12Lf $s y) with | false => false | true => $next)
local macro "m1LM" D:ident s:ident m:ident v:ident : term =>
  `(let y := sub $v $D; match beq (mod (sr $m (mod y 4096)) 2) 1 with | true => true | false => st12Lf $s y)
local macro "m0SM" D:ident s:ident v:ident next:term : term => `(match chkC12 (sub $v $D) $s with | false => false | true => $next)
def chk1 (s m y : ℕ) : Bool := match beq m 0 with | true => chkC12 y s | false => m1L s m y
def chkWA (s m : ℕ) : ℕ → List ℕ → Bool | y, [] => chk1 s m y | y, d :: ds => match chk1 s m y with | false => false | true => chkWA s m (add y d) ds
def chkWC0 (yH s m : ℕ) : ℕ → List ℕ → Bool
  | y, [] => match ble y yH with | false => true | true => chk1 s m y
  | y, d :: ds => match ble y yH with | false => true | true => match chk1 s m y with | false => false | true => chkWC0 yH s m (add y d) ds
def chkWCA (yL yH s m : ℕ) : ℕ → List ℕ → Bool
  | y, [] => match ble y yH with | false => true | true => match ble yL y with | false => true | true => chk1 s m y
  | y, d :: ds => match ble y yH with | false => true | true => match ble yL y with | false => chkWCA yL yH s m (add y d) ds | true => match chk1 s m y with | false => false | true => chkWCA yL yH s m (add y d) ds
def chkWS (D s m : ℕ) : ℕ → List ℕ → Bool | v, [] => chk1 s m (sub v D) | v, d :: ds => match chk1 s m (sub v D) with | false => false | true => chkWS D s m (add v d) ds
def chkWCS (vL vH D s m : ℕ) : ℕ → List ℕ → Bool
  | v, [] => match ble v vH with | false => true | true => match ble vL v with | false => true | true => chk1 s m (sub v D)
  | v, d :: ds => match ble v vH with | false => true | true => match ble vL v with | false => chkWCS vL vH D s m (add v d) ds | true => match chk1 s m (sub v D) with | false => false | true => chkWCS vL vH D s m (add v d) ds
def chkAllAM (C s m : ℕ) : VTree → Bool
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => let y0:=add C v0;m1S s m y0 (let y1:=add y0 d1;m1S s m y1 (let y2:=add y1 d2;m1S s m y2 (let y3:=add y2 d3;m1S s m y3 (let y4:=add y3 d4;m1S s m y4 (let y5:=add y4 d5;m1S s m y5 (let y6:=add y5 d6;m1S s m y6 (let y7:=add y6 d7;m1S s m y7 (let y8:=add y7 d8;m1S s m y8 (let y9:=add y8 d9;m1S s m y9 (let y10:=add y9 d10;m1S s m y10 (let y11:=add y10 d11;m1S s m y11 (let y12:=add y11 d12;m1S s m y12 (let y13:=add y12 d13;m1S s m y13 (let y14:=add y13 d14;m1S s m y14 (let y15:=add y14 d15;m1S s m y15 (let y16:=add y15 d16;m1S s m y16 (let y17:=add y16 d17;m1S s m y17 (let y18:=add y17 d18;m1S s m y18 (let y19:=add y18 d19;m1S s m y19 (let y20:=add y19 d20;m1S s m y20 (let y21:=add y20 d21;m1S s m y21 (let y22:=add y21 d22;m1S s m y22 (let y23:=add y22 d23;m1L s m y23)))))))))))))))))))))))
  | .Ls _ _ v0 ds => chkWA s m (add C v0) ds
  | .N _ _ _ l r => match chkAllAM C s m l with | false => false | true => chkAllAM C s m r
def chkAllA0 (C s : ℕ) : VTree → Bool
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => let y0:=add C v0;m0S s y0 (let y1:=add y0 d1;m0S s y1 (let y2:=add y1 d2;m0S s y2 (let y3:=add y2 d3;m0S s y3 (let y4:=add y3 d4;m0S s y4 (let y5:=add y4 d5;m0S s y5 (let y6:=add y5 d6;m0S s y6 (let y7:=add y6 d7;m0S s y7 (let y8:=add y7 d8;m0S s y8 (let y9:=add y8 d9;m0S s y9 (let y10:=add y9 d10;m0S s y10 (let y11:=add y10 d11;m0S s y11 (let y12:=add y11 d12;m0S s y12 (let y13:=add y12 d13;m0S s y13 (let y14:=add y13 d14;m0S s y14 (let y15:=add y14 d15;m0S s y15 (let y16:=add y15 d16;m0S s y16 (let y17:=add y16 d17;m0S s y17 (let y18:=add y17 d18;m0S s y18 (let y19:=add y18 d19;m0S s y19 (let y20:=add y19 d20;m0S s y20 (let y21:=add y20 d21;m0S s y21 (let y22:=add y21 d22;m0S s y22 (let y23:=add y22 d23;chkC12 y23 s)))))))))))))))))))))))
  | .Ls _ _ v0 ds => chkWA s 0 (add C v0) ds
  | .N _ _ _ l r => match chkAllA0 C s l with | false => false | true => chkAllA0 C s r
def chkAllA (C s m : ℕ) (t : VTree) : Bool := match beq m 0 with | true => chkAllA0 C s t | false => chkAllAM C s m t
def chkAllSM (D s m : ℕ) : VTree → Bool
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => m1SM D s m v0 (let v1:=add v0 d1;m1SM D s m v1 (let v2:=add v1 d2;m1SM D s m v2 (let v3:=add v2 d3;m1SM D s m v3 (let v4:=add v3 d4;m1SM D s m v4 (let v5:=add v4 d5;m1SM D s m v5 (let v6:=add v5 d6;m1SM D s m v6 (let v7:=add v6 d7;m1SM D s m v7 (let v8:=add v7 d8;m1SM D s m v8 (let v9:=add v8 d9;m1SM D s m v9 (let v10:=add v9 d10;m1SM D s m v10 (let v11:=add v10 d11;m1SM D s m v11 (let v12:=add v11 d12;m1SM D s m v12 (let v13:=add v12 d13;m1SM D s m v13 (let v14:=add v13 d14;m1SM D s m v14 (let v15:=add v14 d15;m1SM D s m v15 (let v16:=add v15 d16;m1SM D s m v16 (let v17:=add v16 d17;m1SM D s m v17 (let v18:=add v17 d18;m1SM D s m v18 (let v19:=add v18 d19;m1SM D s m v19 (let v20:=add v19 d20;m1SM D s m v20 (let v21:=add v20 d21;m1SM D s m v21 (let v22:=add v21 d22;m1SM D s m v22 (let v23:=add v22 d23;m1LM D s m v23)))))))))))))))))))))))
  | .Ls _ _ v0 ds => chkWS D s m v0 ds
  | .N _ _ _ l r => match chkAllSM D s m l with | false => false | true => chkAllSM D s m r
def chkAllS0 (D s : ℕ) : VTree → Bool
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => m0SM D s v0 (let v1:=add v0 d1;m0SM D s v1 (let v2:=add v1 d2;m0SM D s v2 (let v3:=add v2 d3;m0SM D s v3 (let v4:=add v3 d4;m0SM D s v4 (let v5:=add v4 d5;m0SM D s v5 (let v6:=add v5 d6;m0SM D s v6 (let v7:=add v6 d7;m0SM D s v7 (let v8:=add v7 d8;m0SM D s v8 (let v9:=add v8 d9;m0SM D s v9 (let v10:=add v9 d10;m0SM D s v10 (let v11:=add v10 d11;m0SM D s v11 (let v12:=add v11 d12;m0SM D s v12 (let v13:=add v12 d13;m0SM D s v13 (let v14:=add v13 d14;m0SM D s v14 (let v15:=add v14 d15;m0SM D s v15 (let v16:=add v15 d16;m0SM D s v16 (let v17:=add v16 d17;m0SM D s v17 (let v18:=add v17 d18;m0SM D s v18 (let v19:=add v18 d19;m0SM D s v19 (let v20:=add v19 d20;m0SM D s v20 (let v21:=add v20 d21;m0SM D s v21 (let v22:=add v21 d22;m0SM D s v22 (let v23:=add v22 d23;chkC12 (sub v23 D) s)))))))))))))))))))))))
  | .Ls _ _ v0 ds => chkWS D s 0 v0 ds
  | .N _ _ _ l r => match chkAllS0 D s l with | false => false | true => chkAllS0 D s r
def chkAllS (D s m : ℕ) (t : VTree) : Bool := match beq m 0 with | true => chkAllS0 D s t | false => chkAllSM D s m t
def chkR0 (hi yH C s m : ℕ) : VTree → Bool
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => match ble mn hi with | false => true | true => match ble mx hi with | true => chkAllA C s m (.L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23) | false => chkWC0 yH s m (add C v0) [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
  | .Ls mn mx v0 ds => match ble mn hi with | false => true | true => match ble mx hi with | true => chkAllA C s m (.Ls mn mx v0 ds) | false => chkWC0 yH s m (add C v0) ds
  | .N mn mx mid l r =>
    match ble mx hi with
    | true => chkAllA C s m (.N mn mx mid l r)
    | false => match ble mn hi with | false => true | true => match ble hi mid with | true => chkR0 hi yH C s m l | false => match chkAllA C s m l with | false => false | true => chkR0 hi yH C s m r
def chkRA (lo hi yL yH C s m : ℕ) : VTree → Bool
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 =>
    match ble lo mx with
    | false => true
    | true =>
      match ble mn hi with
      | false => true
      | true =>
        match ble lo mn with
        | true => match ble mx hi with | true => chkAllA C s m (.L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23) | false => chkWCA yL yH s m (add C v0) [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
        | false => chkWCA yL yH s m (add C v0) [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
  | .Ls mn mx v0 ds =>
    match ble lo mx with
    | false => true
    | true =>
      match ble mn hi with
      | false => true
      | true =>
        match ble lo mn with
        | true => match ble mx hi with | true => chkAllA C s m (.Ls mn mx v0 ds) | false => chkWCA yL yH s m (add C v0) ds
        | false => chkWCA yL yH s m (add C v0) ds
  | .N mn mx mid l r =>
    match ble lo mn with
    | true =>
      match ble mx hi with
      | true => chkAllA C s m (.N mn mx mid l r)
      | false => match ble mn hi with | false => true | true => match ble hi mid with | true => chkRA lo hi yL yH C s m l | false => match chkAllA C s m l with | false => false | true => chkRA lo hi yL yH C s m r
    | false =>
      match ble lo mx with
      | false => true
      | true =>
        match ble lo mid with
        | false => chkRA lo hi yL yH C s m r
        | true => match ble hi mid with | true => chkRA lo hi yL yH C s m l | false => match chkRA lo hi yL yH C s m l with | false => false | true => match ble mx hi with | true => chkAllA C s m r | false => chkRA lo hi yL yH C s m r
def chkRS (lo hi vL vH D s m : ℕ) : VTree → Bool
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 =>
    match ble lo mx with
    | false => true
    | true =>
      match ble mn hi with
      | false => true
      | true =>
        match ble lo mn with
        | true => match ble mx hi with | true => chkAllS D s m (.L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23) | false => chkWCS vL vH D s m v0 [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
        | false => chkWCS vL vH D s m v0 [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23]
  | .Ls mn mx v0 ds =>
    match ble lo mx with
    | false => true
    | true =>
      match ble mn hi with
      | false => true
      | true =>
        match ble lo mn with
        | true => match ble mx hi with | true => chkAllS D s m (.Ls mn mx v0 ds) | false => chkWCS vL vH D s m v0 ds
        | false => chkWCS vL vH D s m v0 ds
  | .N mn mx mid l r =>
    match ble lo mn with
    | true =>
      match ble mx hi with
      | true => chkAllS D s m (.N mn mx mid l r)
      | false => match ble mn hi with | false => true | true => match ble hi mid with | true => chkRS lo hi vL vH D s m l | false => match chkAllS D s m l with | false => false | true => chkRS lo hi vL vH D s m r
    | false =>
      match ble lo mx with
      | false => true
      | true =>
        match ble lo mid with
        | false => chkRS lo hi vL vH D s m r
        | true => match ble hi mid with | true => chkRS lo hi vL vH D s m l | false => match chkRS lo hi vL vH D s m l with | false => false | true => match ble mx hi with | true => chkAllS D s m r | false => chkRS lo hi vL vH D s m r
def chkBkt1 (J Pm p3a s m yl qm yo : ℕ) (t : VTree) : Bool :=
  match ble yo qm with
  | false => true
  | true =>
    let hi1 := sub qm yo
    match ble (vtMin t) hi1 with
    | false => true
    | true => let C1 := sr (add (mul Pm yo) (mul p3a yl)) J; chkR0 hi1 (add C1 (sr (sub (mul Pm (add hi1 1)) 1) J)) C1 s m t
def chkBkt2 (J NK NKm1 Pm p3a s m yl qm df : ℕ) (t : VTree) : Bool :=
  match ble NK df with
  | true => true
  | false =>
    match ble df (vtMax t) with
    | false => true
    | true =>
      let hr := add qm df; let hi2 := match ble hr NKm1 with | true => hr | false => NKm1
      match ble (vtMin t) hi2 with
      | false => true
      | true =>
        let Yb := mul p3a yl; let PmDf := mul Pm df; let vL2 := sr (add PmDf NKm1) J; let vH2 := sr (sub (mul Pm (add hi2 1)) 1) J
        match ble PmDf Yb with | true => let C2 := sr (sub Yb PmDf) J; chkRA df hi2 (add C2 vL2) (add C2 vH2) C2 s m t | false => chkRS df hi2 vL2 vH2 (sr (sub PmDf Yb) J) s m t
def chkBkt (J NK NKm1 Pm p3a s mi yl qm yo df : ℕ) (t : VTree) : Bool := let m := m12W mi; match chkBkt1 J Pm p3a s m yl qm yo t with | false => false | true => chkBkt2 J NK NKm1 Pm p3a s m yl qm df t
def chkBkts (J NK NKm1 yl qm yo df : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) → Bool | [] => true | (_,Pm,p3a,s,mi,t)::rs => match chkBkt J NK NKm1 Pm p3a s mi yl qm yo df t with | false => false | true => chkBkts J NK NKm1 yl qm yo df rs
def MaskOk (d s m : ℕ) : Prop := d + 96 ≤ 125 ∧ (m = 0 ∨ ∃ th, s ≤ th ∧ chkM12B th 64 0 m = true)
theorem chk1_ok {s m d y n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hT : T^[d] n = y) (hs : 317 * oddCount T n d ≤ 200 * d + s) (h : chk1 s m y = true) : DC n := by
  unfold chk1 at h
  cases hm0 : beq m 0 with
  | true => rw [hm0] at h; exact chkC12_ok hn hd0 hmo.1 h hT hs
  | false =>
    rw [hm0] at h; rcases hmo.2 with h0 | ⟨th, hle, hm⟩; exact absurd h0 (beqNe hm0)
    cases hb : beq (mod (sr m (mod y 4096)) 2) 1 with | true => exact m12_ok hn hd0 (by have := hmo.1; om) hs hle hm (by rw [hT]; exact beqT hb) | false => rw [hb] at h; exact st12Lf_ok hn hd0 (by have := hmo.1; om) h hT hs
theorem lStepM_ok {C s m th d V y v0 d0 n : ℕ} {ds : List ℕ} {next : Bool}
    (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 92 ≤ 125) (hm : chkM12B th 64 0 m = true) (hle : s ≤ th)
    (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hy : y = C + v0)
    (h : (match (match beq (mod (sr m (mod y 4096)) 2) 1 with | true => true | false => st12Lf s y) with | false => false | true => next) = true)
    (hc : add y d0 = C + (v0 + d0) → next = true → InVS V (v0 + d0) ds → DC n) (hi : InVS V v0 (d0 :: ds)) : DC n := by
  cases hb : beq (mod (sr m (mod y 4096)) 2) 1 with
  | true =>
    rw [hb] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
    · exact m12_ok hn hd0 (by om) hs hle hm (by rw [hT, ← hy]; exact beqT hb)
    · exact hc (by rw [nadd, hy]; om) h hr
  | false =>
    rw [hb] at h; dsimp only at h
    cases hst : st12Lf s y with
    | false => rw [hst] at h; cases h
    | true =>
      rw [hst] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · exact st12Lf_ok hn hd0 hd hst (by rw [hT, hy]) hs
      · exact hc (by rw [nadd, hy]; om) h hr
theorem lLastM_ok {C s m th d V y v0 n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 92 ≤ 125)
    (hm : chkM12B th 64 0 m = true) (hle : s ≤ th) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hy : y = C + v0)
    (h : (match beq (mod (sr m (mod y 4096)) 2) 1 with | true => true | false => st12Lf s y) = true) (hi : InVS V v0 []) : DC n := by
  unfold InVS at hi; subst hi; cases hb : beq (mod (sr m (mod y 4096)) 2) 1 with
  | true => exact m12_ok hn hd0 (by om) hs hle hm (by rw [hT, ← hy]; exact beqT hb) | false => rw [hb] at h; exact st12Lf_ok hn hd0 hd h (by rw [hT, hy]) hs
theorem lStep0_ok {C s d V y v0 d0 n : ℕ} {ds : List ℕ} {next : Bool}
    (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hy : y = C + v0)
    (h : (match chkC12 y s with | false => false | true => next) = true)
    (hc : add y d0 = C + (v0 + d0) → next = true → InVS V (v0 + d0) ds → DC n) (hi : InVS V v0 (d0 :: ds)) : DC n := by
  cases hst : chkC12 y s with | false => rw [hst] at h; cases h | true => rw [hst] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩; exact chkC12_ok hn hd0 hd hst (by rw [hT, hy]) hs; exact hc (by rw [nadd, hy]; om) h hr
theorem lStepSM_ok {D s m th d V v v0 d0 n : ℕ} {ds : List ℕ} {next : Bool}
    (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 92 ≤ 125) (hm : chkM12B th 64 0 m = true) (hle : s ≤ th)
    (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hv : v = v0)
    (h : (match (match beq (mod (sr m (mod (sub v D) 4096)) 2) 1 with | true => true | false => st12Lf s (sub v D)) with | false => false | true => next) = true)
    (hc : add v d0 = v0 + d0 → next = true → InVS V (v0 + d0) ds → DC n) (hi : InVS V v0 (d0 :: ds)) : DC n := by
  cases hb : beq (mod (sr m (mod (sub v D) 4096)) 2) 1 with
  | true =>
    rw [hb] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
    · exact m12_ok hn hd0 (by om) hs hle hm (by rw [hT, ← hv]; exact beqT hb)
    · exact hc (by rw [nadd, hv]) h hr
  | false =>
    rw [hb] at h; dsimp only at h
    cases hst : st12Lf s (sub v D) with
    | false => rw [hst] at h; cases h
    | true =>
      rw [hst] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · exact st12Lf_ok hn hd0 hd hst (by rw [hT, hv]; rfl) hs
      · exact hc (by rw [nadd, hv]) h hr
theorem lLastSM_ok {D s m th d V v v0 n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 92 ≤ 125)
    (hm : chkM12B th 64 0 m = true) (hle : s ≤ th) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hv : v = v0)
    (h : (match beq (mod (sr m (mod (sub v D) 4096)) 2) 1 with | true => true | false => st12Lf s (sub v D)) = true) (hi : InVS V v0 []) : DC n := by
  unfold InVS at hi; subst hi; cases hb : beq (mod (sr m (mod (sub v D) 4096)) 2) 1 with
  | true => exact m12_ok hn hd0 (by om) hs hle hm (by rw [hT, ← hv]; exact beqT hb) | false => rw [hb] at h; exact st12Lf_ok hn hd0 hd h (by rw [hT, hv]; rfl) hs
theorem lStepS0_ok {D s d V v v0 d0 n : ℕ} {ds : List ℕ} {next : Bool}
    (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) (hv : v = v0)
    (h : (match chkC12 (sub v D) s with | false => false | true => next) = true)
    (hc : add v d0 = v0 + d0 → next = true → InVS V (v0 + d0) ds → DC n) (hi : InVS V v0 (d0 :: ds)) : DC n := by
  cases hst : chkC12 (sub v D) s with | false => rw [hst] at h; cases h | true => rw [hst] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩; exact chkC12_ok hn hd0 hd hst (by rw [hT, hv]; rfl) hs; exact hc (by rw [nadd, hv]) h hr
theorem chkWA_ok {C s m d V n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ v0 ds, chkWA s m (add C v0) ds = true → InVS V v0 ds → DC n
  | v0, [], h, hi => by unfold InVS at hi; subst hi; exact chk1_ok hn hd0 hmo hT hs h
  | v0, d0 :: ds, h, hi => by
    unfold chkWA at h
    cases h1 : chk1 s m (add C v0) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · exact chk1_ok hn hd0 hmo hT hs h1
      · rw [show add (add C v0) d0 = add C (v0 + d0) by rw [nadd, nadd, nadd]; om] at h; exact chkWA_ok hn hd0 hmo hT hs (v0 + d0) ds h hr
theorem chkWC0_ok {yH C s m d V n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hH : C + V ≤ yH) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ v0 ds, chkWC0 yH s m (add C v0) ds = true → InVS V v0 ds → DC n
  | v0, [], h, hi => by unfold InVS at hi; subst hi; unfold chkWC0 at h; rw [bleOfLe (by rw [nadd]; exact hH)] at h; dsimp only at h; exact chk1_ok hn hd0 hmo hT hs h
  | v0, d0 :: ds, h, hi => by
    unfold chkWC0 at h; rw [bleOfLe (by unfold InVS at hi; rcases hi with rfl | ⟨hv, _⟩ <;> rw [nadd] <;> om : add C v0 ≤ yH)] at h; dsimp only at h
    cases h1 : chk1 s m (add C v0) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · exact chk1_ok hn hd0 hmo hT hs h1
      · rw [show add (add C v0) d0 = add C (v0 + d0) by rw [nadd, nadd, nadd]; om] at h; exact chkWC0_ok hn hd0 hmo hH hT hs (v0 + d0) ds h hr
theorem chkWCA_ok {yL yH C s m d V n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hL : yL ≤ C + V) (hH : C + V ≤ yH) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ v0 ds, chkWCA yL yH s m (add C v0) ds = true → InVS V v0 ds → DC n
  | v0, [], h, hi => by unfold InVS at hi; subst hi; unfold chkWCA at h; rw [bleOfLe (by rw [nadd]; exact hH), bleOfLe (by rw [nadd]; exact hL)] at h; dsimp only at h; exact chk1_ok hn hd0 hmo hT hs h
  | v0, d0 :: ds, h, hi => by
    unfold chkWCA at h; rw [bleOfLe (by unfold InVS at hi; rcases hi with rfl | ⟨hv, _⟩ <;> rw [nadd] <;> om : add C v0 ≤ yH)] at h; dsimp only at h
    cases hlv : ble yL (add C v0) with
    | false =>
      rw [hlv] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · have := bleF hlv; rw [nadd] at this; om
      · rw [show add (add C v0) d0 = add C (v0 + d0) by rw [nadd, nadd, nadd]; om] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs (v0 + d0) ds h hr
    | true =>
      rw [hlv] at h; dsimp only at h
      cases h1 : chk1 s m (add C v0) with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
        · exact chk1_ok hn hd0 hmo hT hs h1
        · rw [show add (add C v0) d0 = add C (v0 + d0) by rw [nadd, nadd, nadd]; om] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs (v0 + d0) ds h hr
theorem chkWS_ok {D s m d V n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ v0 ds, chkWS D s m v0 ds = true → InVS V v0 ds → DC n
  | v0, [], h, hi => by unfold InVS at hi; subst hi; exact chk1_ok hn hd0 hmo hT hs h
  | v0, d0 :: ds, h, hi => by unfold chkWS at h; cases h1 : chk1 s m (sub v0 D) with | false => rw [h1] at h; cases h | true => rw [h1] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩; exact chk1_ok hn hd0 hmo hT hs h1; exact chkWS_ok hn hd0 hmo hT hs (v0 + d0) ds h hr
theorem chkWCS_ok {vL vH D s m d V n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hL : vL ≤ V) (hH : V ≤ vH) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ v0 ds, chkWCS vL vH D s m v0 ds = true → InVS V v0 ds → DC n
  | v0, [], h, hi => by unfold InVS at hi; subst hi; unfold chkWCS at h; rw [bleOfLe hH, bleOfLe hL] at h; dsimp only at h; exact chk1_ok hn hd0 hmo hT hs h
  | v0, d0 :: ds, h, hi => by
    unfold chkWCS at h; rw [bleOfLe (by unfold InVS at hi; rcases hi with rfl | ⟨hv, _⟩ <;> om : v0 ≤ vH)] at h; dsimp only at h
    cases hlv : ble vL v0 with
    | false =>
      rw [hlv] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩
      · have := bleF hlv; om
      · exact chkWCS_ok hn hd0 hmo hL hH hT hs (v0 + d0) ds h hr
    | true =>
      rw [hlv] at h; dsimp only at h
      cases h1 : chk1 s m (sub v0 D) with | false => rw [h1] at h; cases h | true => rw [h1] at h; dsimp only at h; unfold InVS at hi; rcases hi with rfl | ⟨_, hr⟩; exact chk1_ok hn hd0 hmo hT hs h1; exact chkWCS_ok hn hd0 hmo hL hH hT hs (v0 + d0) ds h hr
theorem chkAllAM_ok {C s m th d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hm : chkM12B th 64 0 m = true)
    (hle : s ≤ th) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) : ∀ t, chkAllAM C s m t = true → InVT V ui t → DC n
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨_, _, hin⟩ => by
    unfold chkAllAM at h; dsimp only at h; have hy : add C v0 = C + v0 := rfl
    repeat (refine lStepM_ok hn hd0 (by om) hm hle hT hs hy h (fun hy h hin => ?_) hin)
    exact lLastM_ok hn hd0 (by om) hm hle hT hs hy h hin
  | .Ls _ _ v0 ds, h, ⟨_, _, hin⟩ => chkWA_ok hn hd0 ⟨hd, Or.inr ⟨th, hle, hm⟩⟩ hT hs v0 ds h hin
  | .N _ _ _ l r, h, ⟨_, _, hlr⟩ => by unfold chkAllAM at h; cases hl : chkAllAM C s m l with | false => rw [hl] at h; cases h | true => rw [hl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllAM_ok hn hd0 hd hm hle hT hs l hl a; exact chkAllAM_ok hn hd0 hd hm hle hT hs r h b
theorem chkAllA0_ok {C s d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ t, chkAllA0 C s t = true → InVT V ui t → DC n
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨_, _, hin⟩ => by
    unfold chkAllA0 at h; dsimp only at h; have hy : add C v0 = C + v0 := rfl
    repeat (refine lStep0_ok hn hd0 hd hT hs hy h (fun hy h hin => ?_) hin)
    unfold InVS at hin; subst hin; exact chkC12_ok hn hd0 hd h (by rw [hT, hy]) hs
  | .Ls _ _ v0 ds, h, ⟨_, _, hin⟩ => chkWA_ok hn hd0 ⟨hd, Or.inl rfl⟩ hT hs v0 ds h hin
  | .N _ _ _ l r, h, ⟨_, _, hlr⟩ => by unfold chkAllA0 at h; cases hl : chkAllA0 C s l with | false => rw [hl] at h; cases h | true => rw [hl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllA0_ok hn hd0 hd hT hs l hl a; exact chkAllA0_ok hn hd0 hd hT hs r h b
theorem chkAllA_ok {C s m d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) (t : VTree) (h : chkAllA C s m t = true) (hin : InVT V ui t) : DC n := by
  unfold chkAllA at h; cases hm0 : beq m 0 with
  | true => rw [hm0] at h; exact chkAllA0_ok hn hd0 hmo.1 hT hs t h hin
  | false => rw [hm0] at h; rcases hmo.2 with h0 | ⟨th, hle, hm⟩; exact absurd h0 (beqNe hm0); exact chkAllAM_ok hn hd0 hmo.1 hm hle hT hs t h hin
theorem chkAllSM_ok {D s m th d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hm : chkM12B th 64 0 m = true)
    (hle : s ≤ th) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) : ∀ t, chkAllSM D s m t = true → InVT V ui t → DC n
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨_, _, hin⟩ => by
    unfold chkAllSM at h; dsimp only at h; have hv : v0 = v0 := rfl
    repeat (refine lStepSM_ok hn hd0 (by om) hm hle hT hs hv h (fun hv h hin => ?_) hin)
    exact lLastSM_ok hn hd0 (by om) hm hle hT hs hv h hin
  | .Ls _ _ v0 ds, h, ⟨_, _, hin⟩ => chkWS_ok hn hd0 ⟨hd, Or.inr ⟨th, hle, hm⟩⟩ hT hs v0 ds h hin
  | .N _ _ _ l r, h, ⟨_, _, hlr⟩ => by unfold chkAllSM at h; cases hl : chkAllSM D s m l with | false => rw [hl] at h; cases h | true => rw [hl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllSM_ok hn hd0 hd hm hle hT hs l hl a; exact chkAllSM_ok hn hd0 hd hm hle hT hs r h b
theorem chkAllS0_ok {D s d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hd : d + 96 ≤ 125) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ t, chkAllS0 D s t = true → InVT V ui t → DC n
  | .L24 _ _ v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨_, _, hin⟩ => by
    unfold chkAllS0 at h; dsimp only at h; have hv : v0 = v0 := rfl
    repeat (refine lStepS0_ok hn hd0 hd hT hs hv h (fun hv h hin => ?_) hin)
    unfold InVS at hin; subst hin; exact chkC12_ok hn hd0 hd h (by rw [hT, hv]; rfl) hs
  | .Ls _ _ v0 ds, h, ⟨_, _, hin⟩ => chkWS_ok hn hd0 ⟨hd, Or.inl rfl⟩ hT hs v0 ds h hin
  | .N _ _ _ l r, h, ⟨_, _, hlr⟩ => by unfold chkAllS0 at h; cases hl : chkAllS0 D s l with | false => rw [hl] at h; cases h | true => rw [hl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllS0_ok hn hd0 hd hT hs l hl a; exact chkAllS0_ok hn hd0 hd hT hs r h b
theorem chkAllS_ok {D s m d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) (t : VTree) (h : chkAllS D s m t = true) (hin : InVT V ui t) : DC n := by
  unfold chkAllS at h; cases hm0 : beq m 0 with
  | true => rw [hm0] at h; exact chkAllS0_ok hn hd0 hmo.1 hT hs t h hin
  | false => rw [hm0] at h; rcases hmo.2 with h0 | ⟨th, hle, hm⟩; exact absurd h0 (beqNe hm0); exact chkAllSM_ok hn hd0 hmo.1 hm hle hT hs t h hin
theorem chkR0_ok {hi yH C s m d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hhi : ui ≤ hi) (hH : C + V ≤ yH) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ t, chkR0 hi yH C s m t = true → InVT V ui t → DC n
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨hmn, hmx, hin⟩ => by unfold chkR0 at h; rw [bleOfLe (hmn.trans hhi)] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWC0_ok hn hd0 hmo hH hT hs v0 _ h hin
  | .Ls mn mx v0 ds, h, ⟨hmn, hmx, hin⟩ => by unfold chkR0 at h; rw [bleOfLe (hmn.trans hhi)] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWC0_ok hn hd0 hmo hH hT hs v0 ds h hin
  | .N mn mx mid l r, h, ⟨hmn, hmx, hlr⟩ => by
    unfold chkR0 at h
    cases h2 : ble mx hi with
    | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hlr⟩
    | false =>
      rw [h2] at h; dsimp only at h; rw [bleOfLe (hmn.trans hhi)] at h; dsimp only at h
      cases h3 : ble hi mid with
      | true => rw [h3] at h; have hhm := bleT h3; rcases hlr with ⟨_, a⟩ | ⟨hmu, _⟩; exact chkR0_ok hn hd0 hmo hhi hH hT hs l h a; om
      | false => rw [h3] at h; dsimp only at h; cases hcl : chkAllA C s m l with | false => rw [hcl] at h; cases h | true => rw [hcl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllA_ok hn hd0 hmo hT hs l hcl a; exact chkR0_ok hn hd0 hmo hhi hH hT hs r h b
theorem chkRA_ok {lo hi yL yH C s m d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hlo : lo ≤ ui) (hhi : ui ≤ hi) (hL : yL ≤ C + V) (hH : C + V ≤ yH) (hT : T^[d] n = C + V) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ t, chkRA lo hi yL yH C s m t = true → InVT V ui t → DC n
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨hmn, hmx, hin⟩ => by
    unfold chkRA at h; rw [bleOfLe (hlo.trans hmx), bleOfLe (hmn.trans hhi)] at h; dsimp only at h
    cases h1 : ble lo mn with | false => rw [h1] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs v0 _ h hin | true => rw [h1] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs v0 _ h hin
  | .Ls mn mx v0 ds, h, ⟨hmn, hmx, hin⟩ => by
    unfold chkRA at h; rw [bleOfLe (hlo.trans hmx), bleOfLe (hmn.trans hhi)] at h; dsimp only at h
    cases h1 : ble lo mn with | false => rw [h1] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs v0 ds h hin | true => rw [h1] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWCA_ok hn hd0 hmo hL hH hT hs v0 ds h hin
  | .N mn mx mid l r, h, ⟨hmn, hmx, hlr⟩ => by
    unfold chkRA at h
    cases h1 : ble lo mn with
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : ble mx hi with
      | true => rw [h2] at h; exact chkAllA_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hlr⟩
      | false =>
        rw [h2] at h; dsimp only at h; rw [bleOfLe (hmn.trans hhi)] at h; dsimp only at h
        cases h3 : ble hi mid with
        | true => rw [h3] at h; have hhm := bleT h3; rcases hlr with ⟨_, a⟩ | ⟨hmu, _⟩; exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs l h a; om
        | false => rw [h3] at h; dsimp only at h; cases hcl : chkAllA C s m l with | false => rw [hcl] at h; cases h | true => rw [hcl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllA_ok hn hd0 hmo hT hs l hcl a; exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
    | false =>
      rw [h1] at h; dsimp only at h; rw [bleOfLe (hlo.trans hmx)] at h; dsimp only at h
      cases h2 : ble lo mid with
      | false => rw [h2] at h; have hml := bleF h2; rcases hlr with ⟨hmu, _⟩ | ⟨_, b⟩; om; exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
      | true =>
        rw [h2] at h; dsimp only at h
        cases h3 : ble hi mid with
        | true => rw [h3] at h; have hhm := bleT h3; rcases hlr with ⟨_, a⟩ | ⟨hmu, _⟩; exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs l h a; om
        | false =>
          rw [h3] at h; dsimp only at h
          cases hcl : chkRA lo hi yL yH C s m l with
          | false => rw [hcl] at h; cases h
          | true =>
            rw [hcl] at h; dsimp only at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩
            · exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs l hcl a
            · cases h4 : ble mx hi with | true => rw [h4] at h; exact chkAllA_ok hn hd0 hmo hT hs r h b | false => rw [h4] at h; exact chkRA_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
theorem chkRS_ok {lo hi vL vH D s m d V ui n : ℕ} (hn : 3650000 < n) (hd0 : 0 < d) (hmo : MaskOk d s m) (hlo : lo ≤ ui) (hhi : ui ≤ hi) (hL : vL ≤ V) (hH : V ≤ vH) (hT : T^[d] n = V - D) (hs : 317 * oddCount T n d ≤ 200 * d + s) :
    ∀ t, chkRS lo hi vL vH D s m t = true → InVT V ui t → DC n
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, h, ⟨hmn, hmx, hin⟩ => by
    unfold chkRS at h; rw [bleOfLe (hlo.trans hmx), bleOfLe (hmn.trans hhi)] at h; dsimp only at h
    cases h1 : ble lo mn with | false => rw [h1] at h; exact chkWCS_ok hn hd0 hmo hL hH hT hs v0 _ h hin | true => rw [h1] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllS_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWCS_ok hn hd0 hmo hL hH hT hs v0 _ h hin
  | .Ls mn mx v0 ds, h, ⟨hmn, hmx, hin⟩ => by
    unfold chkRS at h; rw [bleOfLe (hlo.trans hmx), bleOfLe (hmn.trans hhi)] at h; dsimp only at h
    cases h1 : ble lo mn with | false => rw [h1] at h; exact chkWCS_ok hn hd0 hmo hL hH hT hs v0 ds h hin | true => rw [h1] at h; dsimp only at h; cases h2 : ble mx hi with | true => rw [h2] at h; exact chkAllS_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hin⟩ | false => rw [h2] at h; exact chkWCS_ok hn hd0 hmo hL hH hT hs v0 ds h hin
  | .N mn mx mid l r, h, ⟨hmn, hmx, hlr⟩ => by
    unfold chkRS at h
    cases h1 : ble lo mn with
    | true =>
      rw [h1] at h; dsimp only at h
      cases h2 : ble mx hi with
      | true => rw [h2] at h; exact chkAllS_ok hn hd0 hmo hT hs _ h ⟨hmn, hmx, hlr⟩
      | false =>
        rw [h2] at h; dsimp only at h; rw [bleOfLe (hmn.trans hhi)] at h; dsimp only at h
        cases h3 : ble hi mid with
        | true => rw [h3] at h; have hhm := bleT h3; rcases hlr with ⟨_, a⟩ | ⟨hmu, _⟩; exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs l h a; om
        | false => rw [h3] at h; dsimp only at h; cases hcl : chkAllS D s m l with | false => rw [hcl] at h; cases h | true => rw [hcl] at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩; exact chkAllS_ok hn hd0 hmo hT hs l hcl a; exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
    | false =>
      rw [h1] at h; dsimp only at h; rw [bleOfLe (hlo.trans hmx)] at h; dsimp only at h
      cases h2 : ble lo mid with
      | false => rw [h2] at h; have hml := bleF h2; rcases hlr with ⟨hmu, _⟩ | ⟨_, b⟩; om; exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
      | true =>
        rw [h2] at h; dsimp only at h
        cases h3 : ble hi mid with
        | true => rw [h3] at h; have hhm := bleT h3; rcases hlr with ⟨_, a⟩ | ⟨hmu, _⟩; exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs l h a; om
        | false =>
          rw [h3] at h; dsimp only at h
          cases hcl : chkRS lo hi vL vH D s m l with
          | false => rw [hcl] at h; cases h
          | true =>
            rw [hcl] at h; dsimp only at h; rcases hlr with ⟨_, a⟩ | ⟨_, b⟩
            · exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs l hcl a
            · cases h4 : ble mx hi with | true => rw [h4] at h; exact chkAllS_ok hn hd0 hmo hT hs r h b | false => rw [h4] at h; exact chkRS_ok hn hd0 hmo hlo hhi hL hH hT hs r h b
def flatLR (lo hi Pm J : ℕ) : ℕ → List ℕ → List (ℕ×ℕ) → List (ℕ×ℕ)
  | v0, [], acc => let u := div (sl v0 J) Pm; match ble lo u && ble u hi with | true => (u, v0) :: acc | false => acc
  | v0, d :: ds, acc => let u := div (sl v0 J) Pm; let tl := flatLR lo hi Pm J (add v0 d) ds acc; match ble lo u && ble u hi with | true => (u, v0) :: tl | false => tl
def flatVTR (lo hi Pm J : ℕ) : VTree → List (ℕ×ℕ) → List (ℕ×ℕ)
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, acc => match ble lo mx && ble mn hi with | false => acc | true => flatLR lo hi Pm J v0 [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23] acc
  | .Ls mn mx v0 ds, acc => match ble lo mx && ble mn hi with | false => acc | true => flatLR lo hi Pm J v0 ds acc
  | .N mn mx _ l r, acc => match ble lo mx && ble mn hi with | false => acc | true => flatVTR lo hi Pm J l (flatVTR lo hi Pm J r acc)
def lBndOk (Pm J mn mx : ℕ) : ℕ → List ℕ → Bool
  | v0, [] => let u := div (sl v0 J) Pm; ble mn u && ble u mx
  | v0, d :: ds => let u := div (sl v0 J) Pm; match ble mn u && ble u mx with | false => false | true => lBndOk Pm J mn mx (add v0 d) ds
def tBndOk (Pm J : ℕ) : VTree → Bool
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 => lBndOk Pm J mn mx v0 [d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23] | .Ls mn mx v0 ds => lBndOk Pm J mn mx v0 ds
  | .N mn mx mid l r => ble mn (vtMin l) && ble (vtMax l) mid && ble (add mid 1) (vtMin r) && ble (vtMax r) mx && ble mn mid && ble mid mx && tBndOk Pm J l && tBndOk Pm J r
theorem flatLR_mem {lo hi Pm J mn mx u V : ℕ} : ∀ v0 ds acc, lBndOk Pm J mn mx v0 ds = true → (u,V) ∈ flatLR lo hi Pm J v0 ds acc → (u,V) ∈ acc ∨ (v0 ≤ V ∧ mn ≤ u ∧ u ≤ mx ∧ InVS V v0 ds)
  | v0, [], acc, h, hm => by
    unfold lBndOk at h; dsimp only at h; simp only [Bool.and_eq_true] at h; unfold flatLR at hm; dsimp only at hm
    cases hrg : (ble lo (div (sl v0 J) Pm) && ble (div (sl v0 J) Pm) hi) with
    | false => rw [hrg] at hm; exact Or.inl hm
    | true =>
      rw [hrg] at hm; rcases List.mem_cons.mp hm with heq | ht
      · cases heq; exact Or.inr ⟨le_rfl, bleT h.1, bleT h.2, rfl⟩
      · exact Or.inl ht
  | v0, d0 :: ds, acc, h, hm => by
    unfold lBndOk at h; dsimp only at h; set u0 := div (sl v0 J) Pm
    cases hb : (ble mn u0 && ble u0 mx) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; simp only [Bool.and_eq_true] at hb; unfold flatLR at hm; dsimp only at hm
      cases hrg : (ble lo u0 && ble u0 hi) with
      | false => rw [hrg] at hm; rcases flatLR_mem (add v0 d0) ds acc h hm with ha | ⟨a0, a1, a2, a3⟩; exact Or.inl ha; rw [nadd] at a0 a3; exact Or.inr ⟨(Nat.le_add_right v0 d0).trans a0, a1, a2, Or.inr ⟨(Nat.le_add_right v0 d0).trans a0, a3⟩⟩
      | true =>
        rw [hrg] at hm; rcases List.mem_cons.mp hm with heq | ht
        · cases heq; exact Or.inr ⟨le_rfl, bleT hb.1, bleT hb.2, Or.inl rfl⟩
        · rcases flatLR_mem (add v0 d0) ds acc h ht with ha | ⟨a0, a1, a2, a3⟩; exact Or.inl ha; rw [nadd] at a0 a3; exact Or.inr ⟨(Nat.le_add_right v0 d0).trans a0, a1, a2, Or.inr ⟨(Nat.le_add_right v0 d0).trans a0, a3⟩⟩
theorem flatVTR_mem {lo hi Pm J u V : ℕ} : ∀ t acc, tBndOk Pm J t = true → (u,V) ∈ flatVTR lo hi Pm J t acc → (u,V) ∈ acc ∨ InVT V u t
  | .L24 mn mx v0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23, acc, h, hm => by unfold flatVTR at hm; cases hrg : (ble lo mx && ble mn hi) with | false => rw [hrg] at hm; exact Or.inl hm | true => rw [hrg] at hm; exact (flatLR_mem v0 _ acc h hm).imp id fun ⟨_, a1, a2, a3⟩ => ⟨a1, a2, a3⟩
  | .Ls mn mx v0 ds, acc, h, hm => by unfold flatVTR at hm; cases hrg : (ble lo mx && ble mn hi) with | false => rw [hrg] at hm; exact Or.inl hm | true => rw [hrg] at hm; exact (flatLR_mem v0 ds acc h hm).imp id fun ⟨_, a1, a2, a3⟩ => ⟨a1, a2, a3⟩
  | .N mn mx mid l r, acc, h, hm => by
    unfold tBndOk at h; simp only [Bool.and_eq_true] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,hl⟩,hr⟩; unfold flatVTR at hm
    cases hrg : (ble lo mx && ble mn hi) with
    | false => rw [hrg] at hm; exact Or.inl hm
    | true =>
      rw [hrg] at hm; have hbd : ∀ t', InVT V u t' → vtMin t' ≤ u ∧ u ≤ vtMax t' := by intro t' ht'; cases t' <;> exact ⟨ht'.1, ht'.2.1⟩
      rcases flatVTR_mem l _ hl hm with hre | hiL
      · rcases flatVTR_mem r acc hr hre with ha | hiR; exact Or.inl ha; have hb := hbd r hiR; have hm1 : mid < u := by have := bleT h3; rw [nadd] at this; om
        exact Or.inr ⟨by have := bleT h5; om, hb.2.trans (bleT h4), Or.inr ⟨hm1, hiR⟩⟩
      · have hb := hbd l hiL; have hm1 : u ≤ mid := hb.2.trans (bleT h2); exact Or.inr ⟨(bleT h1).trans hb.1, hm1.trans (bleT h6), Or.inl ⟨hm1, hiL⟩⟩
def popB (aj ui V : ℕ) : List (ℕ × List (ℕ×ℕ)) → Option (List (ℕ × List (ℕ×ℕ)))
  | [] => none
  | (a,ls)::rs =>
    match beq a aj with
    | false => match popB aj ui V rs with | none => none | some rs' => some ((a,ls)::rs')
    | true => match ls with | [] => none | (u',V')::tl => match beq u' ui && beq V' V with | true => some ((a,tl)::rs) | false => none
theorem popB_mem {aj ui V : ℕ} : ∀ bs bs', popB aj ui V bs = some bs' → (∃ ls, (aj,ls) ∈ bs ∧ (ui,V) ∈ ls) ∧ (∀ a' x, (∃ ls', (a',ls') ∈ bs' ∧ x ∈ ls') → ∃ ls, (a',ls) ∈ bs ∧ x ∈ ls)
  | [], _, h => by cases h
  | (a,ls)::rs, bs', h => by
    unfold popB at h
    cases ha : beq a aj with
    | false =>
      rw [ha] at h
      cases hp : popB aj ui V rs with
      | none => rw [hp] at h; cases h
      | some rs' =>
        rw [hp] at h; cases h; obtain ⟨⟨l0,hl0,hx0⟩,hs⟩ := popB_mem rs rs' hp; refine ⟨⟨l0, List.Mem.tail _ hl0, hx0⟩, fun a' x ⟨l',hl',hx'⟩ => ?_⟩
        rcases List.mem_cons.mp hl' with he | ht
        · cases he; exact ⟨ls, List.Mem.head _, hx'⟩
        · obtain ⟨l1,h1,h2⟩ := hs a' x ⟨l',ht,hx'⟩; exact ⟨l1, List.Mem.tail _ h1, h2⟩
    | true =>
      rw [ha] at h; have := beqT ha; subst this
      cases ls with
      | nil => cases h
      | cons hd tl =>
        rcases hd with ⟨u',V'⟩; dsimp only at h
        cases he : (beq u' ui && beq V' V) with
        | false => rw [he] at h; cases h
        | true =>
          rw [he] at h; cases h; simp only [Bool.and_eq_true] at he; have h1 := beqT he.1; have h2 := beqT he.2; subst h1; subst h2
          refine ⟨⟨(u',V')::tl, List.Mem.head _, List.Mem.head _⟩, fun a' x ⟨l',hl',hx'⟩ => ?_⟩
          rcases List.mem_cons.mp hl' with he2 | ht
          · cases he2; exact ⟨(u',V')::tl, List.Mem.head _, List.Mem.tail _ hx'⟩
          · exact ⟨l', List.Mem.tail _ ht, hx'⟩
def verBnd (a0 J p3s : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) → Bool
  | [] => true | (aj,Pm,p3a,s,mi,t)::rs => match beq p3a (pow 3 aj) && beq Pm (mul p3s p3a) && ble (mul 317 (add a0 aj)) (add (mul 200 (add 15 J)) s) && (beq mi 0 || (ble mi 4 && ble s (m12Th mi))) && tBndOk Pm J t with | false => false | true => verBnd a0 J p3s rs
def initStrR (J lo hi : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) → List (ℕ × List (ℕ×ℕ)) | [] => [] | (aj,Pm,_,_,_,t)::rs => (aj, flatVTR lo hi Pm J t []) :: initStrR J lo hi rs
theorem initStrR_mem {a0 J p3s lo hi sp a ls ui V} (hb : verBnd a0 J p3s sp = true) (h1 : (a,ls) ∈ initStrR J lo hi sp) (h2 : (ui,V) ∈ ls) :
    ∃ Pm p3a s mi t, (a,Pm,p3a,s,mi,t) ∈ sp ∧ p3a = 3 ^ a ∧ Pm = p3s * p3a ∧ 317 * (a0 + a) ≤ 200 * (15 + J) + s ∧ (mi = 0 ∨ (mi ≤ 4 ∧ s ≤ m12Th mi)) ∧ InVT V ui t := by
  induction sp with
  | nil => cases h1
  | cons hd tl ih =>
    rcases hd with ⟨aj,Pm,p3a,s,mi,t⟩; unfold verBnd at hb
    cases hm : (beq p3a (pow 3 aj) && beq Pm (mul p3s p3a) && ble (mul 317 (add a0 aj)) (add (mul 200 (add 15 J)) s) && (beq mi 0 || (ble mi 4 && ble s (m12Th mi))) && tBndOk Pm J t) with
    | false => rw [hm] at hb; cases hb
    | true =>
      rw [hm] at hb; unfold initStrR at h1; rcases List.mem_cons.mp h1 with heq | htl
      · cases heq; simp only [Bool.and_eq_true, Bool.or_eq_true] at hm; rcases hm with ⟨⟨⟨⟨m1,m2⟩,m3⟩,m4⟩,m5⟩
        have hmi : mi = 0 ∨ (mi ≤ 4 ∧ s ≤ m12Th mi) := by rcases m4 with h0 | ⟨ha, hb'⟩; exact Or.inl (beqT h0); exact Or.inr ⟨bleT ha, bleT hb'⟩
        rcases flatVTR_mem t [] m5 h2 with hn | hin; cases hn; exact ⟨Pm,p3a,s,mi,t, List.Mem.head _, beqT m1, beqT m2, bleT m3, hmi, hin⟩
      · obtain ⟨Pm',p3a',s',mi',t',hm',b1,b2,b3,b4,hin'⟩ := ih hb htl; exact ⟨Pm',p3a',s',mi',t', List.Mem.tail _ hm', b1,b2,b3,b4,hin'⟩
def chkA0_2 (J rK p3s ui u a8 y8 er : ℕ) (bs : List (ℕ × List (ℕ×ℕ))) : Option (List (ℕ × List (ℕ×ℕ))) :=
  let ar := mod (sr er 11) 16; let aJ := add a8 ar; let cJ := add (mul (pow 3 ar) (sr y8 rK)) (sr er 15)
  let p3a := pow 3 aJ; let Pm := mul p3s p3a; let V := sr (add (mul Pm ui) (sub (sl cJ J) (mul p3a u))) J
  popB aJ ui V bs
def chkA0_1 (J NK rK p2r W_rem s0 p3s ui : ℕ) (bs : List (ℕ × List (ℕ×ℕ))) : Option (List (ℕ × List (ℕ×ℕ))) :=
  let u := mod (mul ui p3s) NK; let e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456
  match ble s0 (mod e8 2048) with
  | true => some bs
  | false =>
    let a8 := mod (sr e8 11) 16; let y8 := add (mul (pow 3 a8) (sr u 8)) (sr e8 15); let s8 := sub (add s0 (mul 317 a8)) 1600
    let er := mod (sr W_rem (mul 28 (mod y8 p2r))) 268435456
    match ble s8 (mod er 2048) with | true => some bs | false => chkA0_2 J rK p3s ui u a8 y8 er bs
def chkA0P (J NK rK p2r W_rem s0 p3s : ℕ) : ℕ → ℕ → List (ℕ × List (ℕ×ℕ)) → Bool
  | 0, _, _ => true
  | rem+1, ui, bs => match chkA0_1 J NK rK p2r W_rem s0 p3s ui bs with | none => false | some bs' => chkA0P J NK rK p2r W_rem s0 p3s rem (add ui 1) bs'
def verA0R (a0 J rK W_rem p3s lo cnt : ℕ) (sp : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree)) : Bool :=
  chkA0P J (sl 1 J) rK (sl 1 rK) W_rem (sub (mul 317 a0) 3000) p3s cnt lo (initStrR J lo (sub (add lo cnt) 1) sp)
theorem chkA0_2_sp {J rK W_rem p3s ui u a8 y8 : ℕ} {bs bs' : List (ℕ × List (ℕ×ℕ))}
    (hJ : J = 8 + rK) (hWr : chkTK rK (2 ^ rK) 0 W_rem = true) (hT8 : T^[8] u = y8) (ho8 : oddCount T u 8 = a8)
    (h : chkA0_2 J rK p3s ui u a8 y8 (mod (sr W_rem (mul 28 (mod y8 (2 ^ rK)))) 268435456) bs = some bs') :
    (∃ ls, (oddCount T u J, ls) ∈ bs ∧ (ui, ((p3s * 3 ^ oddCount T u J) * ui + (T^[J] u * 2 ^ J - 3 ^ oddCount T u J * u)) / 2 ^ J) ∈ ls) ∧
    (∀ a' x, (∃ l', (a',l') ∈ bs' ∧ x ∈ l') → ∃ l, (a',l) ∈ bs ∧ x ∈ l) := by
  set er := mod (sr W_rem (mul 28 (mod y8 (2 ^ rK)))) 268435456
  unfold chkA0_2 at h; dsimp only at h
  set ar := mod (sr er 11) 16; set aJ := add a8 ar; set cJ := add (mul (pow 3 ar) (sr y8 rK)) (sr er 15)
  have htr := tk_step (K := rK) (y := y8) hWr; dsimp only at htr
  have hTJ : T^[J] u = cJ := by rw [hJ, Nat.add_comm 8 rK, Function.iterate_add_apply, hT8]; exact htr.1
  have hoJ : oddCount T u J = aJ := by rw [hJ, ocAdd u 8 rK, ho8, hT8, htr.2.1]; rfl
  obtain ⟨hm, hsub⟩ := popB_mem bs bs' h
  simp only [← hTJ, ← hoJ, nshr_eq, nshl_eq, nadd, nsub, nmul, npow] at hm
  exact ⟨hm, hsub⟩
theorem chkA0_1_sp {J rK W_rem s0 p3s ui : ℕ} {bs bs' : List (ℕ × List (ℕ×ℕ))}
    (hJ : J = 8 + rK) (hWr : chkTK rK (2 ^ rK) 0 W_rem = true)
    (h : chkA0_1 J (2 ^ J) rK (2 ^ rK) W_rem s0 p3s ui bs = some bs') :
    (let u := (ui * p3s) % 2 ^ J; let e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456; let k8 := mod e8 2048; let a8 := mod (sr e8 11) 16
     let er := mod (sr W_rem (mul 28 (mod (add (mul (pow 3 a8) (sr u 8)) (sr e8 15)) (2 ^ rK)))) 268435456
     s0 ≤ k8 ∨ (k8 < s0 ∧ sub (add s0 (mul 317 a8)) 1600 ≤ mod er 2048) ∨ ∃ ls, (oddCount T u J, ls) ∈ bs ∧ (ui, ((p3s * 3 ^ oddCount T u J) * ui + (T^[J] u * 2 ^ J - 3 ^ oddCount T u J * u)) / 2 ^ J) ∈ ls) ∧
    (∀ a' x, (∃ l', (a',l') ∈ bs' ∧ x ∈ l') → ∃ l, (a',l) ∈ bs ∧ x ∈ l) := by
  unfold chkA0_1 at h; dsimp only at h
  set u := mod (mul ui p3s) (2 ^ J); set e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456; set a8 := mod (sr e8 11) 16
  set y8 := add (mul (pow 3 a8) (sr u 8)) (sr e8 15); set s8 := sub (add s0 (mul 317 a8)) 1600
  set er := mod (sr W_rem (mul 28 (mod y8 (2 ^ rK)))) 268435456
  cases hk8 : ble s0 (mod e8 2048) with
  | true => rw [hk8] at h; cases h; exact ⟨Or.inl (bleT hk8), fun _ _ x => x⟩
  | false =>
    rw [hk8] at h; dsimp only at h; have hgt8 := bleF hk8
    cases hkr : ble s8 (mod er 2048) with
    | true => rw [hkr] at h; cases h; exact ⟨Or.inr (Or.inl ⟨hgt8, bleT hkr⟩), fun _ _ x => x⟩
    | false =>
      rw [hkr] at h; dsimp only at h
      have ht8 := tk_step (K := 8) (y := u) tk8_ok; dsimp only at ht8
      have hT8 : T^[8] u = y8 := ht8.1; have ho8 : oddCount T u 8 = a8 := ht8.2.1
      obtain ⟨hm, hsub⟩ := chkA0_2_sp hJ hWr hT8 ho8 h
      exact ⟨Or.inr (Or.inr hm), hsub⟩
theorem chkA0P_sp {J rK W_rem s0 p3s : ℕ} (hJ : J = 8 + rK) (hWr : chkTK rK (2 ^ rK) 0 W_rem = true) :
    ∀ rem base bs, chkA0P J (2 ^ J) rK (2 ^ rK) W_rem s0 p3s rem base bs = true → ∀ ui, base ≤ ui → ui < base + rem →
      let u := (ui * p3s) % 2 ^ J; let e8 := mod (sr tk8W (mul 28 (mod u 256))) 268435456; let k8 := mod e8 2048; let a8 := mod (sr e8 11) 16
      let er := mod (sr W_rem (mul 28 (mod (add (mul (pow 3 a8) (sr u 8)) (sr e8 15)) (2 ^ rK)))) 268435456
      s0 ≤ k8 ∨ (k8 < s0 ∧ sub (add s0 (mul 317 a8)) 1600 ≤ mod er 2048) ∨ ∃ ls, (oddCount T u J, ls) ∈ bs ∧ (ui, ((p3s * 3 ^ oddCount T u J) * ui + (T^[J] u * 2 ^ J - 3 ^ oddCount T u J * u)) / 2 ^ J) ∈ ls
  | 0, _, _, _, _, h1, h2 => by om
  | rem+1, base, bs, h, ui, h1, h2 => by
    unfold chkA0P at h
    cases h1s : chkA0_1 J (2 ^ J) rK (2 ^ rK) W_rem s0 p3s base bs with
    | none => rw [h1s] at h; cases h
    | some bs' =>
      rw [h1s] at h; obtain ⟨hcur, hsub⟩ := chkA0_1_sp hJ hWr h1s
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hcur
      · rcases chkA0P_sp hJ hWr rem (add base 1) bs' h ui (by rw [nadd]; om) (by rw [nadd]; om) with c1 | c2 | ⟨l',hl',hx'⟩
        · exact Or.inl c1
        · exact Or.inr (Or.inl c2)
        · exact Or.inr (Or.inr (hsub _ _ ⟨l',hl',hx'⟩))
theorem chkBkts_mem {J NK NKm1 yl qm yo df Pm p3a s mi t aj} : ∀ sp, chkBkts J NK NKm1 yl qm yo df sp = true → (aj,Pm,p3a,s,mi,t) ∈ sp → chkBkt J NK NKm1 Pm p3a s mi yl qm yo df t = true
  | [], _, hm => by cases hm
  | (a',Pm',p3a',s',mi',t')::rs, h, hm => by
    unfold chkBkts at h; cases hb : chkBkt J NK NKm1 Pm' p3a' s' mi' yl qm yo df t' with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h; rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact hb
      · exact chkBkts_mem rs h htl
theorem chkBkt_ok {a0 J aj Pm p3a s mi yl qm yo df inv3 n q u ui V : ℕ} (hn : 3650000 < n) (ha0 : 10 ≤ a0) (hJ14 : J ≤ 14)
    (hP : Pm = 3 ^ (a0 + 2) * 3 ^ aj) (hp3 : p3a = 3 ^ aj) (hmi : mi = 0 ∨ (mi ≤ 4 ∧ s ≤ m12Th mi)) (hqm : q ≤ qm) (hqJ : q < 2 ^ J)
    (hinv : (3 ^ (a0 + 2) * inv3) % 2 ^ J = 1) (hyo : yo = ((if yl % 2 ^ J = 0 then 0 else 2 ^ J - yl % 2 ^ J) * inv3) % 2 ^ J) (hdf : df = 2 ^ J - yo)
    (hTd15 : T^[15] n = yl + 3 ^ (a0 + 2) * q) (ho15 : oddCount T n 15 = a0) (hu : u = (yl + 3 ^ (a0 + 2) * q) % 2 ^ J) (hui : ui = (u * inv3) % 2 ^ J)
    (hu_bk : (3 ^ (a0 + 2) * ui) % 2 ^ J = u) (hV : V = (Pm * ui + (T^[J] u * 2 ^ J - p3a * u)) / 2 ^ J) (hajE : aj = oddCount T u J)
    (hsE : 317 * (a0 + aj) ≤ 200 * (15 + J) + s) (t : VTree) (hin : InVT V ui t) (hcb : chkBkt J (2 ^ J) (2 ^ J - 1) Pm p3a s mi yl qm yo df t = true) : DC n := by
  have h2Jp : 0 < 2 ^ J := Nat.two_pow_pos J
  have hqm_e : q = (ui + yo) % 2 ^ J := by
    rw [hui, hyo, ← Nat.add_mod, ← Nat.add_mul]
    have h2 : (u + (if yl % 2 ^ J = 0 then 0 else 2 ^ J - yl % 2 ^ J)) % 2 ^ J = (3 ^ (a0 + 2) * q) % 2 ^ J := by
      rw [hu]; split_ifs with h0
      · rw [Nat.add_zero, Nat.mod_mod, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
      · have hyl : yl % 2 ^ J < 2 ^ J := Nat.mod_lt yl h2Jp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show yl + 3 ^ (a0 + 2) * q + (2 ^ J - yl % 2 ^ J) = 3 ^ (a0 + 2) * q + 2 ^ J * (yl / 2 ^ J + 1) by have := Nat.div_add_mod yl (2 ^ J); rw [Nat.mul_add, Nat.mul_one]; om, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, h2, ← Nat.mul_mod, show 3 ^ (a0 + 2) * q * inv3 = (3 ^ (a0 + 2) * inv3) * q by rg, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hqJ]
  have hui_lt : ui < 2 ^ J := by rw [hui]; exact Nat.mod_lt _ h2Jp
  have hyo_lt : yo < 2 ^ J := by rw [hyo]; exact Nat.mod_lt _ h2Jp
  have hwl : p3a * u ≤ T^[J] u * 2 ^ J := by have := powOcLe u J; rw [← hajE, ← hp3] at this; linarith
  have hwlt : T^[J] u * 2 ^ J - p3a * u < Pm := by
    have hsh : ∀ k x, 2 ^ k * T^[k] x ≤ 3 ^ oddCount T x k * (x + 2 ^ k) := fun k => by
      induction k with
      | zero => intro x; simp [oddCount]
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply']; simp only [oddCount]; have hih := ih x; rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
        · rw [h, Nat.add_zero]; have h2 := tTe h; calc 2 ^ (k + 1) * T (T^[k] x) = 2 ^ k * T^[k] x := by rw [pow_succ, mul_assoc, h2]
            _ ≤ 3 ^ oddCount T x k * (x + 2 ^ k) := hih
            _ ≤ 3 ^ oddCount T x k * (x + 2 ^ (k + 1)) := Nat.mul_le_mul_left _ (by rw [pow_succ]; om)
        · rw [h]; have h2 := tTo h; have h3 := Nat.one_le_pow (oddCount T x k) 3 (by om)
          have h2k : 2 ^ k ≤ 3 ^ oddCount T x k * 3 * 2 ^ k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ k) (by om : 1 ≤ 3 ^ oddCount T x k * 3)
          calc 2 ^ (k + 1) * T (T^[k] x) = 3 * (2 ^ k * T^[k] x) + 2 ^ k := by rw [pow_succ, mul_assoc, h2]; rg
            _ ≤ 3 * (3 ^ oddCount T x k * (x + 2 ^ k)) + 2 ^ k := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hih) _
            _ ≤ 3 ^ (oddCount T x k + 1) * (x + 2 ^ (k + 1)) := by rw [pow_succ, pow_succ]; linarith
    have hJsh := hsh J u; rw [← hajE, ← hp3, Nat.mul_comm (2 ^ J)] at hJsh
    have hsub : T^[J] u * 2 ^ J - p3a * u ≤ p3a * 2 ^ J := by have : p3a * (u + 2 ^ J) = p3a * u + p3a * 2 ^ J := (by rg); om
    have h2J_lt : 2 ^ J < 3 ^ (a0 + 2) := by
      have h1 : 2 ^ J ≤ 2 ^ 14 := Nat.pow_le_pow_right (by om) hJ14
      have h2 : 3 ^ 12 ≤ 3 ^ (a0 + 2) := Nat.pow_le_pow_right (by om) (by om)
      have h3 : 2 ^ 14 < 3 ^ 12 := by decide
      om
    have hlt : p3a * 2 ^ J < 3 ^ (a0 + 2) * p3a := by rw [Nat.mul_comm (3 ^ (a0 + 2))]; exact Nat.mul_lt_mul_of_pos_left h2J_lt (by rw [hp3]; exact Nat.pow_pos (by om))
    rw [hP, ← hp3]; om
  have hV_mul : V * 2 ^ J = Pm * ui + (T^[J] u * 2 ^ J - p3a * u) := by
    set Vraw := Pm * ui + (T^[J] u * 2 ^ J - p3a * u)
    have hmul : (Pm * ui) % 2 ^ J = (p3a * u) % 2 ^ J := by rw [hP, hp3, show 3 ^ (a0 + 2) * 3 ^ aj * ui = 3 ^ aj * (3 ^ (a0 + 2) * ui) by rg, Nat.mul_mod, hu_bk, Nat.mul_mod (3 ^ aj) u, show u % 2 ^ J = u by rw [hu, Nat.mod_mod]]
    have hq_eq : Vraw + p3a * u = Pm * ui + T^[J] u * 2 ^ J := by dsimp only [Vraw]; rw [Nat.add_assoc, Nat.sub_add_cancel hwl]
    have hmod : Vraw % 2 ^ J = 0 := by
      set r1 := Vraw % 2 ^ J; set r2 := (p3a * u) % 2 ^ J
      have h1 : (r1 + r2) % 2 ^ J = r2 := by change (Vraw % 2 ^ J + (p3a * u) % 2 ^ J) % 2 ^ J = _; rw [← Nat.add_mod, hq_eq, Nat.add_mod, hmul, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
      have hlt1 : r1 < 2 ^ J := Nat.mod_lt Vraw h2Jp; have hlt2 : r2 < 2 ^ J := Nat.mod_lt (p3a * u) h2Jp
      by_cases hlt : r1 + r2 < 2 ^ J
      · rw [Nat.mod_eq_of_lt hlt] at h1; om
      · have hm' : (r1 + r2) % 2 ^ J = r1 + r2 - 2 ^ J := by
          have hdv' := Nat.div_add_mod (r1 + r2) (2 ^ J)
          have hq1 : (r1 + r2) / 2 ^ J = 1 := by
            have hge : 1 ≤ (r1 + r2) / 2 ^ J := Nat.div_pos (show 2 ^ J ≤ r1 + r2 by om) h2Jp
            have hlt2 : (r1 + r2) / 2 ^ J < 2 := Nat.div_lt_of_lt_mul (show r1 + r2 < 2 ^ J * 2 by om)
            om
          rw [hq1, Nat.mul_one] at hdv'; om
        om
    have hdv := Nat.div_add_mod Vraw (2 ^ J); rw [hmod, Nat.add_zero] at hdv; rw [hV, Nat.mul_comm, hdv]
  set dL := 15 + J
  have hTdL : T^[dL] n * 2 ^ J = Pm * q + p3a * yl + (T^[J] u * 2 ^ J - p3a * u) := by
    set z := yl + 3 ^ (a0 + 2) * q; obtain ⟨hTa, _⟩ := T_aff J u (z / 2 ^ J); rw [← show z = u + 2 ^ J * (z / 2 ^ J) by rw [hu]; exact (Nat.mod_add_div z (2 ^ J)).symm] at hTa
    have hTL : T^[dL] n = T^[J] u + p3a * (z / 2 ^ J) := by rw [show dL = J + 15 by om, Function.iterate_add_apply, hTd15, hTa, ← hajE, ← hp3]
    rw [hTL, Nat.add_mul]; have hdv : 2 ^ J * (z / 2 ^ J) + u = z := by rw [hu]; exact Nat.div_add_mod z (2 ^ J)
    exact natAddSubEq hwl (by calc p3a * (z / 2 ^ J) * 2 ^ J + p3a * u = p3a * (2 ^ J * (z / 2 ^ J) + u) := by rg
      _ = p3a * z := by rw [hdv]
      _ = Pm * q + p3a * yl := by dsimp [z]; rw [hP, hp3]; rg)
  have hoL : oddCount T n dL = a0 + aj := by set z := yl + 3 ^ (a0 + 2) * q; obtain ⟨_, hoa⟩ := T_aff J u (z / 2 ^ J); rw [← show z = u + 2 ^ J * (z / 2 ^ J) by rw [hu]; exact (Nat.mod_add_div z (2 ^ J)).symm] at hoa; rw [show dL = 15 + J by rfl, ocAdd n 15 J, ho15, hTd15, hoa J le_rfl, ← hajE]
  have hsL : 317 * oddCount T n dL ≤ 200 * dL + s := by rw [hoL]; exact hsE
  have hvt : vtMin t ≤ ui ∧ ui ≤ vtMax t := by cases t <;> exact ⟨hin.1, hin.2.1⟩
  set YL := T^[dL] n; unfold chkBkt at hcb; dsimp only at hcb; set m := m12W mi
  have hmo : MaskOk dL s m := ⟨by om, by
    cases hm0 : beq m 0 with
    | true => exact Or.inl (beqT hm0)
    | false =>
      have hmi_ne : mi ≠ 0 := by intro h0; subst h0; exact beqNe hm0 rfl
      rcases hmi with h0 | ⟨hleM, hsTh⟩; exact absurd h0 hmi_ne; exact Or.inr ⟨m12Th mi, hsTh, m12_arr_ok (by om) hleM⟩⟩
  cases hok1 : chkBkt1 J Pm p3a s m yl qm yo t with
  | false => rw [hok1] at hcb; cases hcb
  | true =>
    rw [hok1] at hcb; by_cases hc1 : ui + yo < 2 ^ J
    · have hq1 : q = ui + yo := by rw [hqm_e, Nat.mod_eq_of_lt hc1]
      unfold chkBkt1 at hok1; rw [bleOfLe (by om : yo ≤ qm)] at hok1; dsimp only at hok1; rw [bleOfLe (hvt.1.trans (by rw [nsub]; om : ui ≤ sub qm yo))] at hok1; dsimp only at hok1
      have hVH : V ≤ sr (sub (mul Pm (add (sub qm yo) 1)) 1) J := by
        rw [nshr_eq, nsub, nmul, nadd, nsub]; have hmu := Nat.mul_le_mul_left Pm (by om : ui ≤ qm - yo); have hmp : Pm * (qm - yo + 1) = Pm * (qm - yo) + Pm := by rg
        calc V = (V * 2 ^ J) / 2 ^ J := (Nat.mul_div_cancel V h2Jp).symm
          _ ≤ (Pm * (qm - yo + 1) - 1) / 2 ^ J := Nat.div_le_div_right (by om)
      have hTe : T^[dL] n = sr (add (mul Pm yo) (mul p3a yl)) J + V := by
        rw [nshr_eq, nadd, nmul, nmul]
        calc YL = (YL * 2 ^ J) / 2 ^ J := (Nat.mul_div_cancel YL h2Jp).symm
          _ = ((Pm * yo + p3a * yl) + V * 2 ^ J) / 2 ^ J := by rw [show (Pm * yo + p3a * yl) + V * 2 ^ J = YL * 2 ^ J by rw [hTdL, hV_mul, hq1]; rg]
          _ = (Pm * yo + p3a * yl) / 2 ^ J + V := Nat.add_mul_div_right _ _ h2Jp
      have hhi1 : ui ≤ sub qm yo := by rw [nsub]; om
      have hH1 : sr (add (mul Pm yo) (mul p3a yl)) J + V ≤ add (sr (add (mul Pm yo) (mul p3a yl)) J) (sr (sub (mul Pm (add (sub qm yo) 1)) 1) J) := Nat.add_le_add_left hVH _
      exact chkR0_ok hn (by om) hmo hhi1 hH1 hTe hsL t hok1 hin
    · unfold chkBkt2 at hcb; rw [bleOfGt (by om : df < 2 ^ J)] at hcb; dsimp only at hcb
      have hq2 : q = ui - df := by rw [hqm_e, show ui + yo = 2 ^ J + (ui - df) by om, Nat.add_mod_left, Nat.mod_eq_of_lt (by om)]
      have hdu : df ≤ ui := by om
      rw [bleOfLe (hdu.trans hvt.2)] at hcb; dsimp only at hcb; set hi2 := match ble (add qm df) (2 ^ J - 1) with | true => add qm df | false => 2 ^ J - 1
      have hui2 : ui ≤ hi2 := by dsimp only [hi2]; cases ble (add qm df) (2 ^ J - 1) with | true => dsimp only; rw [nadd]; have : ui = q + df := (by rw [hq2]; exact (Nat.sub_add_cancel hdu).symm); om | false => exact Nat.le_sub_one_of_lt hui_lt
      rw [bleOfLe (hvt.1.trans hui2)] at hcb; dsimp only at hcb
      have hVL : sr (add (mul Pm df) (2 ^ J - 1)) J ≤ V := by
        rw [nshr_eq, nadd, nmul]; have hmu := Nat.mul_le_mul_left Pm hdu
        calc (Pm * df + (2 ^ J - 1)) / 2 ^ J ≤ ((2 ^ J - 1) + V * 2 ^ J) / 2 ^ J := Nat.div_le_div_right (by om)
          _ = (2 ^ J - 1) / 2 ^ J + V := Nat.add_mul_div_right _ V h2Jp
          _ = V := by rw [Nat.div_eq_of_lt (by om : 2 ^ J - 1 < 2 ^ J), Nat.zero_add]
      have hVH : V ≤ sr (sub (mul Pm (add hi2 1)) 1) J := by
        rw [nshr_eq, nsub, nmul, nadd]; have hmu := Nat.mul_le_mul_left Pm hui2; have hmp : Pm * (hi2 + 1) = Pm * hi2 + Pm := by rg
        calc V = (V * 2 ^ J) / 2 ^ J := (Nat.mul_div_cancel V h2Jp).symm
          _ ≤ (Pm * (hi2 + 1) - 1) / 2 ^ J := Nat.div_le_div_right (by om)
      cases hpy : ble (mul Pm df) (mul p3a yl) with
      | true =>
        rw [hpy] at hcb; dsimp only at hcb; have hle := bleT hpy; rw [nmul, nmul] at hle
        have hTe : T^[dL] n = sr (sub (mul p3a yl) (mul Pm df)) J + V := by
          rw [nshr_eq, nsub, nmul, nmul]; have hmd := Nat.mul_sub_left_distrib Pm ui df; have hmu := Nat.mul_le_mul_left Pm hdu
          calc YL = (YL * 2 ^ J) / 2 ^ J := (Nat.mul_div_cancel YL h2Jp).symm
            _ = ((p3a * yl - Pm * df) + V * 2 ^ J) / 2 ^ J := by rw [show (p3a * yl - Pm * df) + V * 2 ^ J = YL * 2 ^ J by rw [hTdL, hV_mul, hq2, hmd]; om]
            _ = (p3a * yl - Pm * df) / 2 ^ J + V := Nat.add_mul_div_right _ _ h2Jp
        have hL2 : add (sr (sub (mul p3a yl) (mul Pm df)) J) (sr (add (mul Pm df) (2 ^ J - 1)) J) ≤ sr (sub (mul p3a yl) (mul Pm df)) J + V := Nat.add_le_add_left hVL _
        have hH2 : sr (sub (mul p3a yl) (mul Pm df)) J + V ≤ add (sr (sub (mul p3a yl) (mul Pm df)) J) (sr (sub (mul Pm (add hi2 1)) 1) J) := Nat.add_le_add_left hVH _
        exact chkRA_ok hn (by om) hmo hdu hui2 hL2 hH2 hTe hsL t hcb hin
      | false =>
        rw [hpy] at hcb; dsimp only at hcb; have hgt := bleF hpy; rw [nmul, nmul] at hgt
        have hTe : T^[dL] n = V - sr (sub (mul Pm df) (mul p3a yl)) J := by
          rw [nshr_eq, nsub, nmul, nmul]; have hmd := Nat.mul_sub_left_distrib Pm ui df; have hmu := Nat.mul_le_mul_left Pm hdu
          have hsum : YL * 2 ^ J + (Pm * df - p3a * yl) = V * 2 ^ J := by rw [hTdL, hV_mul, hq2, hmd]; om
          have hYV : YL ≤ V := Nat.le_of_mul_le_mul_right (by om : YL * 2 ^ J ≤ V * 2 ^ J) h2Jp
          have hD : Pm * df - p3a * yl = (V - YL) * 2 ^ J := by rw [Nat.mul_sub_right_distrib]; om
          have hDdiv : (Pm * df - p3a * yl) / 2 ^ J = V - YL := by rw [hD, Nat.mul_div_cancel _ h2Jp]
          change YL = V - (Pm * df - p3a * yl) / 2 ^ J; rw [hDdiv]; om
        exact chkRS_ok hn (by om) hmo hdu hui2 hVL hVH hTe hsL t hcb hin
theorem chkHotA0_ok {a0 J rK W_rem yl q qm n : ℕ} (p3s inv3 : ℕ) (sp : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree))
    (ha0 : 10 ≤ a0) (hJ14 : J ≤ 14) (hJr : J = 8 + rK) (hWr : chkTK rK (2 ^ rK) 0 W_rem = true)
    (hp3s : p3s = 3 ^ (a0 + 2)) (hinv : (p3s * inv3) % 2 ^ J = 1) (hbnd : verBnd a0 J p3s sp = true)
    (hver : ∀ ui < 2 ^ J, ∃ lo cnt, lo ≤ ui ∧ ui < lo + cnt ∧ verA0R a0 J rK W_rem p3s lo cnt sp = true)
    (hn : 3650000 < n) (hqm : q ≤ qm) (hqJ : q < 2 ^ J) (hTd15 : T^[15] n = yl + p3s * q) (ho15 : oddCount T n 15 = a0)
    (hok : let yl_m := mod yl (2 ^ J); let yn := match beq yl_m 0 with | true => 0 | false => sub (2 ^ J) yl_m
           let yo := mod (mul yn inv3) (2 ^ J); chkBkts J (2 ^ J) (2 ^ J - 1) yl qm yo (sub (2 ^ J) yo) sp = true) : DC n := by
  have h2Jp : 0 < 2 ^ J := Nat.two_pow_pos J; set z := yl + p3s * q; set u := z % 2 ^ J; set ui := (u * inv3) % 2 ^ J
  have hu_bk : (ui * p3s) % 2 ^ J = u := by dsimp [ui]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show u * inv3 * p3s = u * (p3s * inv3) by rg, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt z h2Jp)]
  obtain ⟨lo, cnt, hlo, hhi, hvr⟩ := hver ui (Nat.mod_lt _ h2Jp); unfold verA0R at hvr
  rw [show sl 1 J = 2 ^ J by rw [nshl_eq, Nat.one_mul], show sl 1 rK = 2 ^ rK by rw [nshl_eq, Nat.one_mul]] at hvr
  have hsp := chkA0P_sp hJr hWr cnt lo _ hvr ui hlo hhi; dsimp only at hsp; rw [hu_bk] at hsp
  have hs0 : 317 * oddCount T n 15 ≤ 200 * 15 + sub (mul 317 a0) 3000 := by rw [ho15, nsub, nmul]; om
  have huz8 : u % 256 = z % 256 := Nat.mod_mod_of_dvd z (by rw [hJr, pow_add]; exact ⟨2 ^ rK, rfl⟩)
  rcases hsp with hk8 | ⟨hgt8, hkr⟩ | ⟨ls, hm1, hm2⟩
  · have hk8' : sub (mul 317 a0) 3000 ≤ mod (mod (sr tk8W (mul 28 (mod (T^[15] n) 256))) 268435456) 2048 := by
      rw [hTd15]; change _ ≤ mod (mod (sr tk8W (mul 28 (z % 256))) 268435456) 2048; rw [← huz8]; exact hk8
    exact tk_kill (K := 8) tk8_ok hn (by om) (by om) hs0 hk8'
  · have ht8 := tk_step (K := 8) (y := z) tk8_ok; dsimp only at ht8; rw [show mod u 256 = mod z 256 from huz8] at hgt8 hkr
    set e8 := mod (sr tk8W (mul 28 (mod z 256))) 268435456; set k8 := mod e8 2048; set a8 := mod (sr e8 11) 16; set c8 := sr e8 15
    have hT23 : T^[23] n = pow 3 a8 * sr z 8 + c8 := by rw [show (23:ℕ)=8+15 by rfl, Function.iterate_add_apply, hTd15]; exact ht8.1
    have ho23 : oddCount T n 23 = a0 + a8 := by rw [show (23:ℕ)=15+8 by rfl, ocAdd n 15 8, ho15, hTd15, ht8.2.1]; rfl
    have h200 : 1600 ≤ k8 + 317 * a8 := ht8.2.2
    rw [nsub, nmul] at hgt8
    have hs8_ok : 317 * oddCount T n 23 ≤ 200 * 23 + sub (add (sub (mul 317 a0) 3000) (mul 317 a8)) 1600 := by
      rw [ho23, nsub, nadd, nsub, nmul, nmul]; om
    have hqr : (z / 256) % 2 ^ rK = u / 256 := by have := divModPow z 256 (2 ^ rK) (by decide) (Nat.two_pow_pos rK); rwa [show 256 * 2 ^ rK = 2 ^ J by rw [hJr, pow_add]; rfl] at this
    have hm23 : T^[23] n % 2 ^ rK = (add (mul (pow 3 a8) (sr u 8)) c8) % 2 ^ rK := by
      rw [hT23, nshr_eq z 8, nshr_eq u 8, nadd, nmul, show (2:ℕ)^8 = 256 by decide]
      have hult : u / 256 < 2 ^ rK := by
        have : u < 256 * 2 ^ rK := by rw [show 256 * 2 ^ rK = 2 ^ J by rw [hJr, pow_add]; rfl]; exact Nat.mod_lt z h2Jp
        om
      rw [Nat.add_mod (pow 3 a8 * (z / 256)), Nat.add_mod (pow 3 a8 * (u / 256)), Nat.mul_mod (pow 3 a8) (z / 256), Nat.mul_mod (pow 3 a8) (u / 256), hqr, Nat.mod_eq_of_lt hult]
    have hkr' : sub (add (sub (mul 317 a0) 3000) (mul 317 a8)) 1600 ≤ mod (mod (sr W_rem (mul 28 (mod (T^[23] n) (2 ^ rK)))) 268435456) 2048 := by
      rw [show mod (T^[23] n) (2 ^ rK) = mod (add (mul (pow 3 a8) (sr u 8)) c8) (2 ^ rK) from hm23]; exact hkr
    exact tk_kill (K := rK) (d := 23) hWr hn (by om) (by om) hs8_ok hkr'
  · obtain ⟨Pm,p3a,s,mi,t, hmem, hp3a, hPm, hsE, hmi, hin⟩ := initStrR_mem hbnd hm1 hm2; dsimp only at hok
    have hyn : (match beq (yl % 2 ^ J) 0 with | true => 0 | false => sub (2 ^ J) (yl % 2 ^ J)) = (if yl % 2 ^ J = 0 then 0 else 2 ^ J - yl % 2 ^ J) := by
      cases hb : beq (yl % 2 ^ J) 0 with | true => have := beqT hb; split_ifs; rfl; om | false => have := beqNe hb; split_ifs; om; rfl
    set yo := ((if yl % 2 ^ J = 0 then 0 else 2 ^ J - yl % 2 ^ J) * inv3) % 2 ^ J; set df := 2 ^ J - yo
    rw [show mod yl (2 ^ J) = yl % 2 ^ J from rfl, hyn] at hok; rw [show mod (mul (if yl % 2 ^ J = 0 then 0 else 2 ^ J - yl % 2 ^ J) inv3) (2 ^ J) = yo from rfl, show sub (2 ^ J) yo = df from rfl] at hok
    exact chkBkt_ok (a0 := a0) (J := J) (aj := oddCount T u J) (Pm := Pm) (p3a := p3a) (s := s) (mi := mi) (yl := yl) (qm := qm) (yo := yo) (df := df) (inv3 := inv3) (n := n) (q := q) (u := u) (ui := ui)
      (V := ((p3s * 3 ^ oddCount T u J) * ui + (T^[J] u * 2 ^ J - 3 ^ oddCount T u J * u)) / 2 ^ J) hn ha0 hJ14 (by rw [hPm, hp3s, hp3a]) hp3a hmi hqm hqJ (by rw [← hp3s]; exact hinv) rfl rfl (by rw [← hp3s]; exact hTd15) ho15
      (by dsimp only [u, z]; rw [hp3s]) rfl (by rw [← hp3s, Nat.mul_comm]; exact hu_bk) (by rw [hPm, hp3a]) rfl hsE t hin (chkBkts_mem sp hok hmem)
open VTree
def bS10 : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) := [(8,3486784401,6561,306,1,(N 9 4081 1879 (N 9 1879 543 (L24 9 543 7661395 1702531 3405062 6810126 17025316 37455690 6810126 13620251 22132911 11917719 3405064 25537971 15322782 17025314 15322786 61291130 15322783 10215189 6810125 90234169 1702529 52778476 11917719 6810126) (N 587 1879 1119 (L24 587 1119 499692982 30645565 8512659 27240504 5107593 10215189 10215188 69803791 1702530 3405062 6810127 6810125 20430378 1702531 28943036 17025312 23835442 32348099 6810124 25537971 44265818 13620253 25537970 32348097) (L24 1137 1879 967889132 59588598 1702532 73208851 8512659 42563285 39158224 42563286 10215189 15322784 59588599 13620251 10215190 44265816 22132910 13620253 11917719 3405063 3405062 10215189 59588602 22132907 54481006 10215189))) (N 1887 4081 3193 (N 1887 3193 2527 (L24 1887 2527 1606338422 37455692 30645565 8512658 25537971 56183539 5107593 37455693 57886068 8512659 95341761 1702530 10215189 1702532 5107594 20430378 30645567 25537970 28943035 13620251 5107597 6810123 25537971 6810126) (L24 2545 3193 2166471269 22132908 13620252 13620251 37455691 22132911 35753159 25537972 15322782 10215188 22132911 86829102 28943035 42563286 3405062 6810127 15322785 32348094 22132911 5107593 6810126 1702532 73208851 8512659)) (N 3209 4081 3787 (L24 3209 3787 2731711709 5107592 6810127 1702532 5107594 10215189 80018978 11917719 28943035 32348097 37455693 13620251 17025313 40860755 15322785 34050628 1702532 40860754 10215188 22132911 25537969 27240503 6810127 17025314) (Ls 3855 4081 3281629364 [8512659,5107593,20430378,30645567,44265815,10215190,18727848,5107592,34050628,15322785]))))),(9,10460353203,19683,623,2,(N 31 4079 1679 (N 31 1679 1007 (L24 31 1007 79167719 531189809 71506324 35753163 245164527 127689858 10215185 25537975 76613913 168550616 45968350 255379712 30645571 51075938 102151888 66398733 260487306 86829105 56183534 30645570 40860754 10215186 122582264 40860754) (L24 1009 1679 2576781355 102151885 158335421 143012641 25537977 127689854 30645565 20430377 107259487 35753157 337101228 51075939 71506322 51075943 40860753 5107602 61291130 35753157 5107597 5107596 153227826 61291130 5107603 76613907)) (N 1711 4079 2399 (L24 1711 2399 4369546961 71506323 280917689 137905044 81721510 30645570 71506320 102151884 45968355 61291131 15322779 20430378 86829104 76613914 61291131 66398733 35753157 61291128 20430380 51075943 51075942 122582264 107259484 97044291) (N 2447 4079 3257 (L24 2447 3257 6249141677 153227832 158335428 35753157 132797454 51075941 40860754 183873399 102151884 122582265 40860756 61291134 5107593 45968348 40860760 51075936 168550623 66398718 163443021 51075941 66398728 97044291 224734152 5107596) (Ls 3339 4079 8527128754 [10215187,153227832,91936695,188980994,40860760,35753153,183873397,66398727,97044291,66398730,97044291,30645567,112367072,132797455,163443018,117474671,45968350,81721508,35753161,76613913,61291130]))))),(10,31381059609,59049,940,3,(N 57 3951 1995 (L24 57 1995 436699340 904044189 61291140 245164523 429037924 980658111 735493583 858075853 980658111 827430288 980658111 643556886 1103240372 704848027 766139142 245164529 321778453 229841739 750816372 1210499853 61291130 1179854302 383069574 245164523) (N 2031 3951 3897 (L24 2031 3897 15560286164 1961316225 980658113 490329058 812107512 245164523 658879663 245164527 1716151698 91936710 520974612 137905065 781461918 888721416 91936695 61291131 122582261 1685506138 275810088 199196196 107259471 674202447 980658111 566942982) (Ls 3951 3951 30270157856 [])))),(11,94143178827,177147,1257,4,(Ls 367 4043 8435192093 [4642803279,4183119734,11767897354,11767897353,11216277177,6435568854,16180858863,5148455094,7722682641,5424265197])),(12,282429536481,531441,1574,0,(Ls 2799 2799 192998113559 []))]
def bS11 : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) := [(7,3486784401,2187,306,1,(N 1 4083 2107 (N 1 2107 1083 (N 1 1083 518 (N 1 518 141 (L24 1 141 851267 851267 5958859 2553800 851263 5958861 851265 3405062 21281644 851265 11917721 15322783 8512656 5107596 1702530 851267 7661391 3405063 2553799 2553795 3405063 10215188 851266 2553797) (N 148 518 362 (L24 148 362 125987329 32348097 15322786 2553795 5107593 4256331 851265 1702530 5107595 18727846 6810126 6810125 7661392 1702532 5107594 13620251 7661392 8512656 5107595 1702531 8512659 11917718 10215190 851265) (L24 372 518 316670852 4256327 8512657 5958861 13620252 10215188 3405063 9363922 5107596 1702530 1702533 1702530 1702532 5107594 1702532 1702531 1702532 4256329 851265 3405062 3405063 13620253 5107593 16174050))) (N 529 1083 701 (L24 529 701 450319571 851265 5958858 851267 8512659 9363921 11917719 10215190 1702532 5107594 13620251 5107597 2553795 4256328 9363923 851266 6810126 2553798 5958858 6810126 15322785 15322781 851266 2553797) (N 705 1083 879 (L24 705 879 600142337 6810125 6810127 1702530 851267 11066454 2553799 11917719 851265 2553798 3405062 851265 5958861 3405063 5958859 10215188 3405063 8512660 2553795 21281643 7661394 4256327 17876580 7661392) (L24 893 1083 760180292 3405063 851267 7661392 1702529 21281644 851267 9363922 851265 5958861 14471517 11917719 8512658 2553798 19579111 10215188 851266 2553797 5958861 17876581 851265 4256328 2553797 7661392)))) (N 1091 2107 1586 (N 1091 1586 1258 (L24 1091 1258 928730906 20430378 5107593 1702532 1702530 3405064 3405063 5958861 4256327 851266 2553797 1702534 33199362 16174047 5107596 2553798 2553795 5107596 1702530 1702532 8512657 3405062 10215190 851265) (N 1268 1586 1426 (L24 1268 1426 1079404940 4256327 1702531 5958861 851265 19579112 2553796 15322785 5107593 8512659 5107592 6810127 1702532 5107594 10215189 2553798 1702530 2553797 7661392 1702532 5107594 851265 8512656 11066457) (L24 1434 1586 1220715049 7661392 15322781 851269 2553795 3405062 1702533 8512656 3405063 5958861 12768985 10215189 5107593 851268 4256327 5958862 2553795 851267 2553796 2553801 6810123 851265 6810125 17876581))) (N 1594 2107 1757 (L24 1594 1757 1356917564 5958861 6810125 2553799 4256327 1702531 15322782 851268 11066454 1702530 851268 2553795 1702532 9363924 12768984 15322785 9363922 22132911 2553795 1702532 1702530 5958862 851265 1702530) (N 1763 2107 1939 (L24 1763 1939 1500781472 16174049 9363922 6810126 3405062 5107594 851268 5107593 10215189 851267 9363921 851266 6810126 8512656 5958863 11066452 10215188 6810127 10215189 3405062 3405063 7661392 851267 6810124) (L24 1962 2107 1670183351 6810125 851265 1702531 5107596 1702530 5107596 1702530 3405063 5107596 4256328 851265 6810126 13620252 13620251 7661392 3405062 5958862 851265 6810126 8512659 14471514 3405063 1702532))))) (N 2117 4083 3125 (N 2117 3125 2636 (N 2117 2636 2259 (L24 2117 2259 1802129536 4256329 851268 5107593 16174050 2553798 1702529 851266 2553797 4256329 1702532 12768985 15322782 15322785 11917718 6810127 1702532 1702531 851267 2553795 3405064 851265 2553797 5107594) (N 2260 2636 2433 (L24 2260 2433 1923860537 11066454 2553798 4256327 851265 6810127 851265 851267 5107594 7661390 2553799 5958858 6810126 27240503 8512659 11917719 3405064 1702530 14471519 9363922 2553797 7661391 1702531 3405063) (L24 2434 2636 2071980773 5958858 9363924 851264 11917722 3405064 10215186 5958861 21281642 6810127 9363924 7661390 5958861 9363922 3405062 4256329 2553798 6810125 17025316 851265 7661391 5958860 7661392 7661393))) (N 2643 3125 2794 (L24 2643 2794 2249895307 6810127 1702530 5107596 5107593 9363924 851264 851268 5958859 1702533 1702529 7661392 23835441 10215188 851265 10215190 10215189 851267 851263 6810126 3405063 851267 851265 12768985) (N 2809 3125 2963 (L24 2809 2963 2391205418 6810125 1702531 5958860 6810127 17025314 7661392 3405062 6810126 1702531 15322785 5107593 3405062 6810127 6810126 851265 2553797 5958862 5107593 851265 6810126 5958860 6810127 851264) (L24 2969 3125 2527407932 851268 23835441 2553795 1702532 3405064 1702530 3405062 6810127 6810125 17876580 2553798 1702531 3405063 2553798 10215189 851264 1702531 5958864 4256327 851265 5958859 10215188 13620252)))) (N 3129 4083 3643 (N 3129 3643 3300 (L24 3129 3300 2663610448 851266 5958861 6810126 2553798 20430377 1702531 851267 2553795 4256329 2553797 851266 1702530 5107596 6810125 2553799 5958858 31496832 6810126 5958860 7661391 5958862 15322782 851267) (N 3311 3643 3475 (L24 3311 3475 2818540810 2553798 851265 2553799 12768983 3405064 9363924 851264 14471518 851268 2553795 13620251 851266 6810126 7661394 5958857 5107594 17025315 1702532 5107593 3405064 13620251 1702534 6810123) (L24 3476 3643 2958999655 15322783 3405063 6810126 6810125 7661392 1702530 5107596 3405063 8512656 1702532 1702531 27240504 3405062 21281644 8512659 1702529 2553798 851265 4256329 3405062 1702531 3405063 1702533))) (N 3651 4083 3797 (L24 3651 3797 3107971156 6810127 11917718 1702533 1702530 3405064 2553798 7661391 4256328 6810126 4256330 9363921 7661391 8512657 7661393 16174048 3405063 4256331 2553795 3405063 851265 851267 7661392 851264) (N 3801 4083 3946 (L24 3801 3946 3235661014 6810127 6810126 9363924 5107593 851265 5958861 3405063 10215188 2553796 6810126 15322784 5107594 3405062 3405063 1702534 11917719 3405063 1702530 1702532 10215189 2553799 1702530 3405062) (Ls 3954 4083 3365904671 [6810125,6810127,851264,5107594,7661393,1702531,12768987,3405063,12768986,2553795,6810126,7661391,14471518,6810126,1702530,851268,11066453]))))))),(8,10460353203,6561,623,2,(N 3 4093 2049 (N 3 2049 1014 (N 3 1014 373 (N 3 373 197 (L24 3 197 7661395 5107593 2553802 10215186 48522144 20430377 53629743 2553799 25537968 12768987 5107601 12768982 61291131 10215189 17876583 2553791 81721510 10215188 35753167 28091765 7661389 25537977 7661394 7661385) (L24 205 373 523528424 15322782 56183541 2553795 12768986 12768991 38306952 5107592 20430379 15322782 45968348 2553801 30645565 7661391 12768986 2553798 10215193 35753157 30645563 28091776 2553789 20430380 12768988 7661387)) (N 379 1014 612 (L24 379 612 967889132 5107593 10215189 45968348 5107594 35753166 40860750 45968348 35753161 71506323 17876583 38306952 12768987 28091769 43414553 38306955 10215189 2553799 28091766 12768987 5107602 17876574 15322781 28091775) (N 617 1014 819 (L24 617 819 1575692858 22984175 5107597 2553792 2553804 28091763 45968348 25537971 53629744 2553795 5107593 25537977 28091765 5107603 2553789 33199368 2553795 38306955 58737336 5107593 17876580 28091768 43414555 33199362) (L24 825 1014 2106882667 5107597 61291130 15322783 51075945 35753160 35753159 2553799 22984173 2553800 2553793 10215189 10215188 76613920 25537968 12768986 22984174 5107596 15322784 25537968 12768988 7661394 5107593 17876583)))) (N 1025 2049 1411 (N 1025 1411 1203 (L24 1025 1203 2617642102 5107594 5107593 30645573 2553795 48522141 35753162 5107594 10215189 2553798 45968355 43414544 17876587 7661394 7661385 20430378 7661388 30645567 5107596 15322781 2553798 25537974 76613914 2553795) (L24 1217 1411 3107971160 22984173 28091768 38306965 2553788 25537975 7661394 2553795 45968346 12768987 20430380 7661389 43414554 51075942 2553798 5107592 56183539 15322782 10215188 33199365 7661392 5107596 15322779 35753162)) (N 1417 2049 1627 (L24 1417 1627 3618730592 25537971 2553801 12768981 84275310 17876579 10215187 56183541 38306955 22984175 35753161 5107593 56183537 30645565 2553801 7661394 2553795 22984173 5107593 10215189 10215188 15322786 56183535 5107599) (N 1629 2049 1850 (L24 1629 1850 4160135591 17876586 28091765 7661392 33199368 28091763 7661390 15322783 25537971 22984179 51075941 40860754 2553801 25537968 10215189 56183538 56183535 33199368 7661388 10215188 43414554 12768988 25537968 2553798) (L24 1853 2049 4732186157 15322784 40860754 5107596 30645567 22984173 28091766 12768990 22984173 15322782 10215188 12768991 5107593 45968348 40860760 7661385 20430378 22984173 2553800 35753157 5107597 25537968 35753163 35753160))))) (N 2050 4093 3146 (N 2050 3146 2521 (N 2050 2521 2275 (L24 2050 2275 5235284204 25537977 33199353 33199365 22984175 10215187 35753163 61291128 10215189 10215191 12768988 22984173 10215189 17876579 38306956 2553798 7661391 15322782 2553801 22984170 71506322 2553799 68952522 35753163) (L24 2299 2521 5871179695 17876583 17876578 22984176 5107596 22984169 33199366 38306955 10215189 15322785 66398724 22984178 10215187 38306958 25537971 5107592 84275311 10215189 58737333 5107596 17876577 2553801 10215189 25537968)) (N 2525 3146 2701 (L24 2525 2701 6448337855 15322784 5107591 35753163 5107592 15322785 35753160 28091772 12768982 2553801 7661387 17876590 28091763 7661390 28091767 35753166 56183535 10215185 25537975 25537970 2553799 28091765 10215190 10215189) (N 2708 3146 2909 (L24 2708 2909 6915682739 94490493 2553798 7661391 30645567 15322784 12768988 22984169 10215193 51075938 12768991 2553795 17876583 10215189 33199358 15322783 2553800 7661389 33199365 20430377 43414552 5107592 30645571 30645561) (L24 2917 3146 7449426343 2553802 71506323 28091763 63844932 2553801 35753153 20430378 30645567 5107597 22984175 12768982 25537974 7661394 81721508 7661389 10215189 15322781 2553802 68952522 7661391 28091766 20430377 12768987)))) (N 3153 4093 3604 (N 3153 3604 3407 (L24 3153 3407 8052122479 40860754 5107596 5107590 51075945 2553798 7661391 61291130 45968355 35753154 10215190 56183541 10215185 25537972 71506323 5107593 17876583 28091765 30645565 2553801 7661388 102151887 12768986 12768991) (L24 3430 3604 8759524295 7661391 28091772 22984169 10215189 10215187 20430378 20430377 12768991 63844925 5107594 20430378 5107599 25537968 10215189 15322781 2553802 38306955 45968346 15322785 28091772 7661388 2553797 25537975)) (N 3613 4093 3843 (L24 3613 3843 9226869173 53629743 58737336 20430378 51075939 10215191 28091772 12768982 5107596 15322781 12768991 38306952 40860753 5107602 30645560 30645570 35753157 5107597 5107596 5107590 25537971 33199364 30645571 33199358) (N 3850 4093 4085 (L24 3850 4085 9832119103 7661392 15322782 17876583 33199368 28091763 48522144 17876589 63844920 56183540 5107594 10215189 10215186 15322791 35753153 63844933 2553795 5107593 20430378 30645567 28091772 56183534 12768987 15322780) (Ls 4086 4093 10434815239 [12768982,5107596]))))))),(9,31381059609,19683,940,3,(N 38 4057 2293 (N 38 2293 837 (N 38 837 490 (L24 38 490 291132893 68952525 321778434 61291140 191534787 53629736 137905045 76613913 168550616 45968350 337101221 168550621 53629749 61291121 145566436 214518963 344762628 237503124 153227831 30645565 344762622 191534793 15322773 38306963) (L24 501 837 3838357151 45968355 61291130 45968350 84275316 68952510 61291130 99598099 390730959 153227835 91936692 30645570 84275316 452022099 107259471 61291128 76613924 45968341 122582264 107259484 53629749 183873393 61291130 84275302)) (N 861 2293 1337 (L24 861 1337 6596458094 61291131 122582264 490329058 61291134 91936701 84275316 383069574 99598077 145566446 176211997 61291131 38306961 53629749 61291121 444360708 15322783 61291130 76613935 107259462 229841748 444360708 91936695 245164529) (N 1354 2293 1795 (L24 1354 1795 10373524109 390730968 30645567 91936695 61291131 122582261 107259487 176212004 68952523 137905043 283471492 727832196 84275316 99598077 30645560 30645570 84275316 130243642 107259486 91936710 107259471 222180354 84275300 107259487) (L24 1802 2293 13805827505 635895491 229841752 76613907 153227832 620572716 38306961 45968340 7661409 38306946 61291131 15322779 107259482 76613914 61291131 160889229 22984169 114920896 314117028 122582262 153227832 191534796 467344881 45968340)))) (N 2309 4057 3123 (N 2309 3123 2660 (L24 2309 2660 17690152994 107259483 45968348 91936696 7661403 91936695 61291131 7661394 114920867 114920872 91936695 61291140 61291125 183873398 45968350 383069574 597588537 145566447 114920865 30645567 91936695 38306961 114920871 84275325) (L24 2674 3123 20486560904 252825912 76613913 61291130 122582266 160889226 574604361 275810094 130243656 68952525 383069570 30645571 84275316 7661379 61291131 344762622 68952522 61291140 76613904 122582264 45968355 45968350 214518956 168550618)) (N 3165 4057 3571 (L24 3165 3571 24248304125 275810097 61291131 7661394 76613922 38306945 91936696 107259486 260487312 122582259 283471491 61291140 7661381 137905044 99598098 84275302 245164527 61291130 38306965 191534787 168550608 306455667 314117049 68952525) (N 3587 4057 4043 (L24 3587 4043 27481411343 168550611 91936695 183873399 61291130 38306961 283471492 229841739 91936695 214518962 38306965 406053750 168550605 153227832 91936695 38306967 122582262 68952525 383069568 183873399 61291130 61291131 68952535 283471488) (Ls 4051 4057 31036297000 [45968350])))))),(10,94143178827,59049,1257,4,(N 19 4005 1437 (L24 19 1437 436699340 965335329 1654860558 735493583 1838733964 827430288 1126224558 1539939690 3079879383 3079879382 275810089 2941974338 850414471 1356066285 2574227547 137905065 781461918 2850037641 275810088 2528259207 413715132 298794294 1172192877 1287113774) (N 1605 4005 2933 (L24 1605 2933 36889600121 114920883 1815749778 643556886 1103240372 1470987169 2574227553 183873393 1241145432 3999246372 1149208722 1149208713 850414473 3286736946 91936695 183873392 1585908061 574604361 781461918 4412961507 229841772 505651815 1218161268 1356066279) (Ls 3110 4005 71480782799 [1172192877,1011303671,321778453,229841739,2022607355,1562923876,2482290837,850414473,620572698,1057272035,2620195888,91936710,252825948,2229464889,1953654845,436699309,1654860558])))),(11,282429536481,177147,1574,0,(Ls 421 3813 29029012460 [50749057341,7722682641,19720421757,21444234840,6274679601,17651846031,34476261795,9653353281,8825923013,34752071884,22616427717])),(12,847288609443,531441,1891,0,(Ls 933 933 192998113559 []))]
def bS12 : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) := [(6,3486784401,729,306,1,(N 6 4092 2046 (N 6 2046 923 (N 6 923 461 (N 6 461 213 (N 6 213 132 (L24 6 132 5107595 5107595 851266 851265 4256328 1702533 2553798 851264 11066454 10215190 11066453 2553798 851265 6810126 851266 2553797 1702531 8512658 8512657 10215188 6810127 4256328 4256328 851268) (L24 133 213 113218343 851265 1702533 851264 851266 1702532 851265 4256329 851265 851267 1702531 1702532 5107594 3405062 851266 2553797 4256328 3405063 5958862 5107593 4256328 6810126 6810126 3405063)) (N 218 461 337 (L24 218 337 185575931 5958858 851265 5958861 8512656 4256330 851266 8512656 2553797 2553798 5107594 2553798 1702532 5107594 2553798 5107592 5958861 5107597 6810123 7661391 2553798 851265 5958861 4256327) (L24 342 461 291132878 5958861 851265 11066454 4256331 4256327 2553798 851265 7661391 3405063 3405064 4256328 2553797 6810127 851264 851266 4256328 7661393 14471518 851265 4256327 2553798 4256329 3405063))) (N 465 923 687 (N 465 687 582 (L24 465 582 395838562 1702531 1702533 851265 2553797 7661391 3405063 5958862 2553798 2553794 1702533 5107594 3405062 10215189 851266 2553797 8512657 851267 5958859 19579113 5958858 1702532 1702531 2553798) (L24 586 687 498841715 851265 6810126 851268 1702529 2553798 3405064 1702529 3405064 3405062 3405064 3405062 851268 9363922 851265 11066454 1702532 1702531 5958861 851265 10215188 851266 8512658 2553796)) (N 707 923 822 (L24 707 822 601844867 2553798 851265 9363923 851265 2553798 23835442 5107593 2553797 7661392 6810126 851265 3405062 5107594 1702533 6810125 1702531 851268 5107593 1702532 1702530 3405064 2553798 851265) (L24 831 923 707401816 2553798 851265 2553798 851265 851269 2553795 3405062 3405063 6810126 11917720 10215189 10215188 851266 4256328 851268 851265 3405062 851266 5107596 1702530 851265 851267 2553796)))) (N 930 2046 1423 (N 930 1423 1179 (N 930 1179 1046 (L24 930 1046 791677124 851265 2553797 7661391 2553799 13620251 851265 851266 6810126 11066454 1702532 5107594 3405063 851265 15322785 5107593 851265 5107596 1702530 851268 2553795 1702532 851265 6810127) (L24 1048 1179 892126480 5107594 4256327 5958862 6810125 15322783 4256328 4256328 16174050 3405062 1702531 4256331 851265 1702530 5107596 3405062 4256328 3405064 3405062 1702533 8512656 851265 2553798 4256329)) (N 1187 1423 1298 (L24 1187 1298 1010452414 1702531 5958861 10215189 5107593 5107595 851266 6810126 851265 2553797 851266 5958861 4256328 2553797 4256328 4256329 11917721 5107594 3405062 5958862 851265 3405062 1702531 851267) (L24 1306 1423 1111753036 1702531 851267 6810124 7661391 2553797 9363925 1702530 2553797 851266 1702532 851265 1702531 5107596 1702530 5107596 5107593 2553797 4256329 3405062 6810127 851267 14471515 11917721))) (N 1432 2046 1678 (N 1432 1678 1569 (L24 1432 1569 1219012517 851265 851267 1702530 6810127 1702530 5107596 22984173 2553798 851265 1702532 4256329 3405062 5107594 851268 16174049 9363921 851266 6810126 8512656 2553797 3405064 8512656 1702532) (L24 1570 1678 1336487186 10215188 6810127 10215189 3405062 851265 2553798 4256329 3405062 851268 5958859 851265 5958860 1702531 17025315 1702532 851265 1702531 2553797 2553799 851265 851265 5107596 1702530)) (N 1682 2046 1807 (L24 1682 1807 1431828947 851265 1702532 2553799 5107593 851265 5958861 11066453 2553799 11066453 2553798 851265 8512657 7661394 9363921 3405063 17876580 3405063 851265 851267 4256329 3405062 851265 851266) (N 1812 2046 1938 (L24 1812 1938 1542493493 5107593 851265 17876583 1702529 2553798 851265 9363922 3405063 5958861 15322782 5958860 3405063 3405064 2553798 6810126 851265 4256327 851266 5958861 1702532 1702531 3405062 3405064) (L24 1939 2046 1650604237 2553798 851265 4256329 5958860 5107594 851268 6810125 7661392 851265 7661391 3405063 2553797 4256329 3405063 851265 6810126 2553797 3405063 6810127 1702530 5107596 5107593 2553797)))))) (N 2051 4092 3051 (N 2051 3051 2567 (N 2051 2567 2325 (N 2051 2325 2156 (L24 2051 2156 1745945998 3405063 851268 5958859 5958860 3405064 1702530 4256328 6810126 12768987 7661391 2553797 851265 851266 2553797 851266 6810126 851265 5107596 3405063 851264 2553798 8512657 851267) (L24 2157 2325 1836180166 2553799 10215186 12768987 8512656 5958860 6810127 17025314 9363922 1702532 4256329 2553797 851265 851266 5958861 6810125 11066454 5107594 851268 7661391 851265 13620252 851265 6810126)) (N 2329 2567 2452 (L24 2329 2452 1982597870 2553797 4256329 2553798 851264 851266 4256328 851268 5107593 10215188 6810127 1702533 1702529 851266 1702532 5107594 13620251 5107594 6810126 9363923 7661392 2553798 851265 9363924) (L24 2453 2567 2088154819 851266 851265 1702532 4256329 3405063 851265 851267 5958859 19579113 851265 3405062 2553798 851265 851266 12768987 5107593 6810126 12768987 3405062 6810126 851266 851265 851265))) (N 2573 3051 2803 (N 2573 2803 2702 (L24 2573 2702 2190306707 6810125 2553799 5107593 3405062 4256328 2553799 6810126 3405062 11917720 4256328 2553798 4256328 9363923 5107594 5958860 8512657 1702533 11066454 1702532 851265 2553799 1702530 3405062) (L24 2710 2803 2306930111 851264 3405064 2553797 851265 3405064 16174049 1702531 3405063 4256328 6810126 2553797 851266 851265 5958861 3405063 851267 5958859 851265 2553797 3405063 1702531 2553797 4256329)) (N 2809 3051 2925 (L24 2809 2925 2391205418 4256327 851266 2553797 4256328 2553799 851265 5958861 7661390 1702534 6810123 9363926 6810124 3405063 1702530 5107596 4256327 2553798 7661392 851265 5958861 5107593 6810126 1702532) (L24 2927 3051 2491654772 13620251 9363924 4256329 8512656 851268 5958858 9363924 10215188 2553798 851265 2553796 5107595 1702531 1702532 1702531 1702533 851264 3405064 851265 1702532 6810127 851264 11066454)))) (N 3053 4092 3558 (N 3053 3558 3324 (N 3053 3324 3165 (L24 3053 3165 2598914254 1702530 851269 17025312 6810126 11066454 2553797 5107594 2553797 3405063 5107594 5958861 1702532 5107593 851266 2553798 851265 6810126 3405063 2553797 1702534 5958858 851265 851267) (L24 3171 3324 2699363609 6810125 13620253 11917719 2553798 851265 851265 5107596 3405063 851264 5107594 2553798 1702532 1702531 7661391 19579113 851265 2553797 851265 3405063 18727846 11066456 5107594 3405062)) (N 3326 3558 3447 (L24 3326 3447 2831309795 3405063 1702533 4256328 2553797 6810127 851264 3405063 1702531 5958860 851266 851267 1702530 3405064 9363924 851265 15322784 2553795 14471517 8512657 5958861 3405062 3405064 1702530) (L24 3448 3558 2935164215 851265 5107593 2553798 2553797 851266 2553797 4256329 3405063 1702532 5958859 2553797 851265 2553798 6810127 851264 5958862 15322782 851265 10215189 6810126 4256328 5958861 851265))) (N 3559 4092 3794 (N 3559 3794 3666 (L24 3559 3666 3029654708 1702532 5107594 5107596 2553797 5107594 851265 2553797 2553798 851265 1702534 2553795 3405063 5958861 3405063 851264 851266 1702532 9363922 851267 19579111 9363923 4256328 851266) (L24 3673 3794 3126699002 6810126 5107593 4256331 851265 1702530 851268 4256327 8512656 2553798 6810126 851266 5107593 8512658 7661392 6810126 1702530 11917721 4256328 3405064 3405062 851266 4256328 2553798)) (N 3797 4092 3906 (L24 3797 3906 3232255951 851266 2553797 4256329 3405062 11066454 3405063 6810127 851265 2553797 1702531 7661393 851265 5107594 3405063 5958861 4256328 4256328 2553797 2553799 1702530 8512658 3405063 5107594) (N 3910 4092 4034 (L24 3910 4034 3328448978 851265 5107596 1702530 2553797 851266 1702532 851265 851265 3405064 1702532 11917719 3405063 1702531 13620252 3405063 16174050 5107593 2553797 2553799 1702530 4256328 851267 18727846) (Ls 4035 4092 3434857193 [5958861,4256327,2553798,851265,6810127,1702532,10215187,16174050])))))))),(7,10460353203,2187,623,2,(N 3 4094 2054 (N 3 2054 1061 (N 3 1061 539 (N 3 539 269 (N 3 269 97 (L24 3 97 7661393 2553800 7661389 2553804 22984167 12768990 22984170 5107596 2553797 7661391 22984174 2553797 17876583 20430375 15322786 2553795 2553798 2553795 5107596 2553798 22984173 22984175 5107594 7661394) (L24 108 269 275810102 2553795 38306955 12768984 33199364 17876581 10215188 7661392 7661390 51075943 12768990 17876576 10215190 5107596 15322781 5107597 2553795 40860756 17876579 15322783 15322782 33199364 10215189 28091770)) (N 270 539 405 (L24 270 405 689525237 33199364 2553799 15322781 7661392 15322782 10215188 7661395 30645564 30645567 7661394 38306954 17876581 5107593 2553797 7661392 10215191 25537968 12768988 5107593 2553797 22984180 28091763 5107596) (L24 406 539 1036841654 2553795 5107596 15322781 10215190 2553801 12768981 71506322 5107594 7661394 2553795 2553798 28091766 17876582 7661392 15322781 20430378 33199366 15322781 2553796 2553801 7661388 35753163 15322781))) (N 540 1061 789 (N 540 789 670 (L24 540 670 1379050474 15322783 12768984 5107595 33199366 35753160 2553795 10215189 22984175 25537972 5107593 10215189 10215188 7661392 25537971 10215188 20430378 12768991 2553795 22984173 7661390 15322783 12768987 5107596) (L24 671 789 1713597902 12768989 25537968 20430382 5107593 45968348 5107594 2553798 2553795 2553797 28091776 28091763 5107592 5107597 5107593 7661391 2553797 5107594 28091771 5107594 7661390 2553799 12768984 35753162)) (N 795 1061 939 (L24 795 939 2030268752 25537971 2553797 7661391 5107594 12768996 35753151 28091769 2553798 5107596 15322781 12768984 30645568 25537974 10215185 28091770 7661391 15322784 12768988 17876576 10215190 10215189 12768986 33199362) (L24 942 1061 2405676934 25537975 7661394 2553795 7661388 15322785 5107593 5107596 5107593 7661391 2553797 15322786 22984173 28091768 5107594 5107599 5107590 45968348 7661395 5107592 33199362 22984177 15322782 7661391)))) (N 1062 2054 1563 (N 1062 1563 1301 (N 1062 1301 1183 (L24 1062 1183 2712132595 2553796 5107596 15322782 17876583 5107596 15322779 35753162 12768984 2553799 12768983 12768988 2553801 12768981 17876580 5107596 15322781 5107594 40860755 17876583 10215187 22984173 5107596 15322782) (L24 1188 1301 3033911042 17876576 43414554 12768984 20430378 2553799 2553795 2553798 7661391 15322784 25537969 7661393 7661392 22984173 10215195 2553791 22984177 5107593 10215189 10215188 2553796 12768990 17876576 5107597)) (N 1305 1563 1438 (L24 1305 1438 3332705309 5107593 17876580 5107599 5107590 45968351 40860760 2553789 5107596 15322781 12768987 15322783 2553800 22984171 12768986 5107597 10215186 15322782 20430378 10215188 5107597 10215189 28091772 25537968) (L24 1439 1563 3674914127 5107595 2553799 22984173 33199365 17876577 5107595 10215190 22984173 12768986 28091770 10215188 12768985 5107596 5107593 10215189 10215188 12768991 25537968 7661394 2553795 15322784 33199362 5107594))) (N 1564 2054 1803 (N 1564 1803 1689 (L24 1564 1689 3994138775 5107596 17876577 10215189 2553801 12768981 38306958 2553797 10215189 20430378 2553799 12768984 2553798 10215188 22984173 56183542 25537968 7661394 17876579 2553799 7661390 10215187 7661396 12768982) (L24 1691 1803 4318471016 15322781 2553798 5107597 25537968 2553797 33199366 12768984 20430378 2553798 2553795 10215189 10215188 5107597 10215189 22984173 33199362 10215189 12768989 10215187 7661391 5107593 22984179 2553795)) (N 1813 2054 1911 (L24 1813 1911 4630034270 5107592 28091770 2553797 7661392 7661391 2553800 35753161 10215189 7661387 10215189 38306959 7661394 2553795 2553795 12768987 2553801 5107589 17876581 12768987 10215189 5107593 10215191 5107591) (L24 1922 2054 4908398161 7661392 5107592 15322785 35753160 7661392 2553795 5107596 25537971 2553801 7661387 5107594 48522149 28091767 7661394 2553795 15322784 10215193 22984169 2553796 5107596 56183537 7661392 10215189))))) (N 2059 4094 3011 (N 2059 3011 2534 (N 2059 2534 2291 (N 2059 2291 2185 (L24 2059 2185 5258268373 2553799 17876577 10215188 5107597 5107593 20430377 7661392 63844929 7661394 2553795 20430378 2553798 5107592 2553799 5107593 25537974 30645563 20430378 5107594 35753160 10215189 10215188 5107597) (L24 2186 2291 5582600615 5107596 2553795 10215186 7661397 10215189 25537968 7661390 2553799 12768984 2553800 5107591 2553798 33199365 5107592 7661392 7661393 12768985 22984175 7661392 33199362 10215188 22984174 10215189)) (N 2296 2534 2407 (L24 2296 2407 5863518305 22984170 12768987 7661394 20430374 7661398 38306952 15322782 2553801 10215185 7661391 5107594 12768990 25537970 12768984 17876580 2553798 5107594 2553798 10215189 2553795 10215191 5107597 25537967) (L24 2411 2534 6157204976 25537974 7661394 2553795 20430374 2553799 10215189 30645567 15322784 7661389 15322782 10215188 2553798 10215193 51075938 7661392 7661394 28091766 5107596 5107593 15322785 7661390 15322783 10215189))) (N 2547 3011 2771 (N 2547 2771 2661 (L24 2547 2661 6504521390 5107599 25537968 30645567 2553798 5107592 2553799 5107592 5107594 15322785 2553801 12768980 17876581 20430377 7661391 35753161 5107596 5107593 10215188 10215190 28091769 7661394 15322779 15322784) (L24 2663 2771 6800761862 20430378 2553804 2553789 20430380 12768984 7661391 5107594 7661393 7661392 5107596 5107593 12768986 2553795 2553802 33199359 2553798 22984173 2553801 7661388 10215188 76613916 2553799 2553795)) (N 2774 3011 2887 (L24 2774 2887 7084233350 15322781 71506324 7661391 20430374 7661392 20430377 2553798 5107594 15322782 7661396 12768981 5107597 5107593 17876583 5107596 5107590 43414551 5107595 2553799 2553795 5107595 2553799 2553795) (L24 2895 3011 7393242806 5107593 5107596 20430378 7661390 17876580 28091775 12768982 22984172 7661392 2553798 12768984 15322785 15322781 12768991 7661388 2553797 25537972 7661390 15322783 10215188 35753161 2553801 2553795)))) (N 3012 4094 3503 (N 3012 3503 3281 (N 3012 3281 3166 (L24 3012 3166 7692037076 45968348 7661392 5107596 17876577 10215189 33199362 20430380 10215187 10215188 20430379 5107596 2553795 25537977 22984169 5107594 38306961 48522143 2553798 10215189 10215187 12768986 7661392 20430377) (L24 3167 3281 8087875634 15322785 5107593 20430378 25537974 7661390 5107594 20430378 5107599 25537968 2553795 5107595 2553799 15322781 12768985 5107596 5107593 5107593 5107595 7661395 45968346 12768986 2553799 33199362)) (N 3282 3503 3397 (L24 3282 3397 8381562311 2553795 35753163 12768984 28091768 20430382 25537968 25537973 5107594 5107593 2553801 12768981 7661397 7661394 35753153 7661392 7661391 2553800 33199360 5107596 2553798 2553795 2553801 2553795) (L24 3399 3503 8680356578 7661393 12768985 30645567 7661391 22984173 5107595 12768985 5107602 30645560 12768985 15322782 2553803 12768982 5107596 15322781 2553798 2553795 2553802 5107596 5107590 17876579 7661392 22984173))) (N 3532 4094 3782 (N 3532 3782 3667 (L24 3532 3667 9020011603 2553799 22984173 15322782 12768986 38306965 2553788 25537975 30645563 17876581 7661391 35753160 5107596 5107593 10215188 10215189 7661392 56183540 5107594 2553795 5107595 2553799 10215186 12768987) (L24 3668 3782 9367328024 35753153 2553799 5107593 10215188 25537971 15322786 5107596 2553795 5107593 7661391 12768987 30645567 2553795 5107596 5107592 35753161 35753160 10215188 2553801 15322780 12768987 2553798 5107596)) (N 3783 4094 3909 (L24 3783 3909 9661014692 12768986 2553798 2553795 7661392 53629740 12768986 7661391 53629741 2553801 7661387 15322786 2553795 2553798 28091772 28091765 5107593 25537972 2553801 7661394 2553795 20430374 7661392 10215189) (N 3913 4094 4043 (L24 3913 4043 9993008323 53629741 10215188 2553798 5107594 5107593 5107596 17876586 7661384 28091770 25537977 15322779 12768984 7661394 2553795 5107595 7661392 17876580 15322782 22984179 15322781 17876577 20430378 10215189) (Ls 4044 4094 10327555754 [5107592,20430379,15322782,12768987,10215189,15322781,7661391,22984174,10215192,7661391])))))))),(8,31381059609,6561,940,3,(N 1 4095 1985 (N 1 1985 947 (N 1 947 343 (N 1 343 174 (L24 1 174 7661395 7661395 68952525 91936692 30645570 61291131 30645563 91936698 206857573 68952521 84275310 30645565 7661391 15322784 45968350 30645563 30645565 61291134 61291131 76613916 45968348 107259484 53629749 15322773) (L24 190 343 1455664391 45968355 61291130 45968350 99598082 53629744 7661388 53629742 7661392 137905047 45968348 76613917 15322781 168550615 38306958 22984173 15322782 114920880 38306952 15322784 38306956 7661394 22984176 38306952)) (N 347 947 558 (L24 347 558 2658502862 91936692 199196181 15322781 107259481 53629755 99598077 7661394 61291128 76613924 45968341 7661390 114920874 7661392 99598092 114920870 168550612 99598092 22984173 15322782 91936698 45968351 7661392 61291131) (N 559 947 782 (L24 559 782 4282717855 15322783 99598091 68952523 122582262 107259486 91936695 61291140 38306952 22984173 15322782 22984179 91936701 7661385 45968351 137905045 61291131 183873398 45968350 84275307 22984170 275810097 22984176 61291131) (L24 783 947 5998869557 30645561 53629755 38306943 22984178 237503137 30645567 91936695 84275309 15322783 7661387 45968353 7661390 76613935 53629718 53629744 38306955 122582265 68952528 22984169 61291131 15322786 61291130 15322783)))) (N 961 1985 1385 (N 961 1385 1173 (L24 961 1173 7362597242 160889226 91936695 38306954 91936699 61291140 53629736 7661389 153227828 30645570 45968350 275810094 7661394 30645567 68952519 22984176 61291131 7661388 114920873 107259487 22984169 61291131 76613916 30645571) (L24 1180 1385 9040441985 38306955 45968346 15322785 38306957 160889224 122582262 214518962 15322783 122582264 91936705 76613907 137905049 15322783 53629749 7661381 91936699 30645567 53629746 30645560 30645570 38306952 61291132 76613919)) (N 1390 1985 1575 (L24 1390 1575 10649334197 107259486 84275301 7661409 38306946 61291131 7661394 7661385 91936701 15322781 76613914 15322782 45968348 53629743 107259487 22984169 137905051 122582259 168550614 91936697 30645565 91936701 22984175 7661389) (N 1579 1985 1771 (L24 1579 1771 12097337192 45968348 145566448 38306952 38306955 153227832 53629740 61291130 15322783 122582264 30645565 122582265 107259483 45968348 91936696 7661403 45968340 45968355 61291131 7661394 7661385 107259482 76613914 38306958) (L24 1774 1985 13591308536 68952521 114920877 7661389 183873395 45968353 15322779 76613916 15322782 84275310 84275307 38306955 22984175 130243657 7661394 30645561 91936698 291132882 91936695 107259479 38306968 45968340 7661391 15322784))))) (N 1991 4095 2974 (N 1991 2974 2396 (N 1991 2396 2177 (L24 1991 2177 15253830494 30645567 22984173 107259483 45968348 68952523 22984173 38306957 30645565 99598101 99598080 107259480 22984179 22984173 68952522 7661391 15322782 38306967 61291125 68952522 114920876 45968350 22984169 260487313) (L24 2190 2396 16778447405 84275307 45968346 15322784 45968346 15322785 76613914 91936698 91936701 61291130 30645564 38306962 68952525 191534787 30645567 91936695 68952521 30645571 30645561 22984179 99598086 122582264 30645567 191534791)) (N 2405 2974 2588 (L24 2405 2588 18425646578 7661391 53629749 7661381 68952523 53629743 7661391 61291130 45968355 45968344 91936698 76613916 45968348 30645565 137905053 137905041 53629746 68952519 61291134 15322781 130243660 7661388 183873399 7661394) (N 2595 2974 2790 (L24 2595 2790 19881310963 45968350 15322781 91936696 107259486 68952521 30645571 91936695 61291131 130243653 61291134 137905047 84275310 61291140 7661381 15322780 15322785 38306958 68952521 53629743 45968355 45968350 38306952 176212004) (L24 2791 2974 21382943696 61291134 15322782 84275313 38306952 153227835 130243653 7661387 15322786 15322782 45968348 191534794 61291131 38306952 84275309 38306955 53629741 22984176 15322781 68952529 68952525 91936692 30645570 68952525)))) (N 2987 4095 3566 (N 2987 3566 3177 (L24 2987 3177 22884576434 22984173 252825921 99598091 22984170 76613920 38306954 22984174 45968348 76613917 38306961 84275303 15322783 91936697 53629744 7661388 30645567 22984175 191534787 38306965 38306952 45968346 84275310 53629740) (N 3185 3566 3367 (L24 3185 3367 24401531951 15322782 107259482 15322783 53629749 99598080 153227832 61291130 30645565 38306967 22984166 15322786 61291134 22984176 68952525 76613907 22984179 91936695 38306958 145566441 7661388 53629742 38306956 153227829) (L24 3375 3566 25857196336 68952535 130243647 61291131 38306961 53629749 38306946 22984175 45968350 61291128 84275309 38306956 122582264 107259484 61291130 114920881 53629731 15322785 99598089 38306958 30645563 84275311 68952522 22984173))) (N 3571 4095 3746 (L24 3571 3746 27358829072 30645564 91936700 68952532 99598086 91936695 76613913 114920874 7661391 30645567 15322784 45968350 84275307 61291130 7661389 53629742 130243653 137905054 30645567 53629749 38306946 22984175 38306956 7661394) (N 3759 4095 3970 (L24 3759 3970 28799170676 15322781 107259481 91936701 61291131 153227828 76613916 53629753 237503124 84275310 7661391 53629749 7661381 30645565 122582265 30645567 53629745 137905045 22984170 53629743 114920880 15322773 38306963 45968350) (Ls 3975 4095 30454031240 [45968355,30645560,30645570,45968350,30645561,114920873,7661392,15322782,145566447,145566429,15322791,99598086,7661388,183873399]))))))),(9,94143178827,19683,1257,4,(N 43 4083 2225 (N 43 2225 883 (N 43 883 435 (L24 43 435 988319515 137905045 850414470 206857557 1516955526 137905038 45968355 321778436 643556893 91936692 114920886 620572698 735493587 183873396 183873395 551620192 91936701 712509413 275810089 114920870 459683491 137905065 781461918 91936695) (L24 494 883 11354182222 68952523 137905043 1011303688 183873393 275810088 528636021 1999623186 45968340 45968355 183873392 137905045 160889229 22984169 114920896 436699290 344762628 1493971335 183873398 45968350 1126224558 114920865 160889223 114920871)) (N 983 2225 1378 (L24 983 1378 22593443557 114920887 68952510 344762622 68952522 137905044 597588543 321778440 275810097 68952525 114920867 91936696 367746798 712509413 390730959 229841752 1149208722 91936695 183873399 919366979 896382814 574604355 183873399 1172192907) (N 1381 2225 1777 (L24 1381 1777 31741145027 321778434 252825927 436699310 45968350 505651842 114920870 942351151 183873396 344762622 206857566 229841750 45968350 1516955526 413715128 160889233 183873393 390730959 850414473 482667651 321778443 735493583 183873397 229841748) (L24 1811 2225 41624340061 551620192 91936695 183873392 436699339 1149208722 160889207 321778444 91936710 413715125 160889227 942351150 965335335 873398628 275810094 827430282 252825930 91936695 68952525 114920867 114920872 91936695 735493587 597588537)))) (N 2252 4083 3121 (N 2252 3121 2647 (L24 2252 2647 51760361042 436699296 183873396 160889226 574604361 275810094 1241145432 505651829 827430286 321778443 666541062 68952521 137905044 22984207 160889193 344762622 666541062 505651836 505651835 321778453 229841739 91936695 252825927 574604355) (L24 2695 3121 61942350334 413715154 1149208722 459683481 551620187 643556890 344762628 390730955 620572716 321778453 68952510 160889229 390730959 275810097 643556886 137905052 45968341 229841748 298794272 942351151 620572725 482667651 91936710 505651829)) (N 3182 4083 3603 (L24 3182 3603 73135643327 390730968 183873393 229841748 666541062 942351149 114920886 436699309 413715141 689525231 229841752 229841739 620572716 91936710 114920856 183873396 1608892224 45968340 229841748 45968348 91936696 160889229 390730968 1562923863) (N 3607 4083 4033 (L24 3607 4033 82903917494 344762628 252825912 137905043 1264129603 68952525 413715141 91936695 735493583 45968355 45968350 1126224558 620572698 344762631 574604352 459683490 620572716 68952525 666541058 1264129603 321778437 91936695 160889229 68952525) (Ls 4063 4083 93384701074 [68952535,344762609,45968350])))))),(10,282429536481,59049,1574,0,(N 55 4007 1459 (L24 55 1459 3792388810 3792388810 4619819073 11997739095 5654106936 413715132 2758100945 3861341320 1930670661 5792011980 7722682632 4137151419 275810087 1585908061 5998869558 1723813083 7929540198 8825923013 2620195888 344762658 4619819043 1654860558 7722682641 827430288) (N 1587 4007 2999 (L24 1587 2999 109427654902 275810089 3792388809 3930293832 137905065 13583647134 5033534205 2758100946 1241145432 3999246372 9653353281 4412961507 3309721134 4068198918 1172192877 3585531218 4895629186 620572698 8205350315 4619819074 965335329 1654860558 6067822083 9377543192) (Ls 3031 4007 208995098912 [6343632171,275810088,3240768633,1172192877,7722682641,1103240372,10618688641,1999623186,3378673641,2344385814,5929917012,8825923013,551620192,3585531231,2482290837,5240391804,2482290837])))),(11,847288609443,177147,1891,0,(Ls 423 3635 87500752442 [41164656597,68056140708,66194422614,99291633921,72813864870,52955538089,34752071884,71159004297,78192161739,27718914441,52128107826])),(12,2541865828329,531441,2208,0,(Ls 311 311 192998113559 []))]
def bS13 : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) := [(5,3486784401,243,306,1,(N 5 4073 1996 (N 5 1996 985 (N 5 985 467 (N 5 467 159 (L24 5 159 4256329 4256329 3405063 1702532 12768985 851268 5958858 19579112 5958859 8512658 4256328 851266 2553798 851265 7661391 1702532 11066454 8512657 6810126 5958860 6810127 3405062 6810127 851265) (N 163 467 276 (L24 163 276 138756313 2553798 1702531 5958860 11066455 1702532 5107593 851266 2553798 851265 11066454 1702532 7661391 851266 5958861 1702530 6810126 2553797 11066455 2553797 3405063 4256329 3405063 851265) (L24 287 467 244313263 5107594 2553798 3405063 22132908 5107596 3405062 1702531 10215189 11066454 6810126 4256330 9363921 851266 3405063 5958861 13620251 7661391 851266 2553797 3405064 10215189 5107593 14471517))) (N 470 985 688 (N 470 688 586 (L24 470 586 400094890 3405063 10215189 5107594 5958860 3405063 5958862 851265 3405062 1702531 2553798 3405063 2553797 4256329 3405063 10215188 851265 2553798 6810127 1702530 5107596 5107593 6810125 3405063) (L24 587 688 499692980 5958861 851265 3405063 3405062 3405064 4256328 6810126 851265 1702532 1702531 1702532 14471518 851265 2553797 3405063 8512657 5107596 3405063 851264 2553798 8512657 851265 851267)) (N 711 985 851 (L24 711 851 605249930 5958861 4256327 3405063 851266 5958861 1702530 5107596 5107593 17025314 3405063 851266 1702532 6810126 1702531 4256328 19579112 5107594 8512659 4256327 3405063 6810126 851266 2553797) (L24 856 985 728683460 3405063 2553797 4256329 3405062 5107594 2553797 6810126 10215189 1702531 5958861 1702532 5107594 851265 12768986 851266 4256328 2553797 3405063 851266 17025315 3405063 10215188 851266)))) (N 986 1996 1500 (N 986 1500 1292 (N 986 1292 1130 (L24 986 1130 839348003 1702532 851265 3405063 4256329 6810126 7661391 12768987 851265 2553797 3405063 4256329 9363924 5107593 2553797 4256329 23835441 851265 851265 5107596 4256327 2553798 851265 14471517) (L24 1135 1292 966186596 24686706 5958861 851265 4256328 5107595 1702531 9363923 8512657 1702533 11066453 2553798 851265 11917720 2553797 3405064 3405062 3405064 14471516 6810127 3405062 851266 4256328 2553798)) (N 1295 1500 1383 (L24 1295 1383 1102389112 851266 2553797 4256329 851265 2553798 6810126 3405062 851266 2553797 1702531 6810126 5107596 5107593 851265 3405063 2553797 3405064 851265 6810126 5958860 1702534 2553794 3405064) (L24 1384 1500 1178151761 2553797 3405064 3405062 5107594 5107596 8512656 2553797 2553798 7661392 6810126 851265 4256328 2553797 4256329 1702532 1702531 851265 12768986 4256329 3405063 5958861 4256327 4256329))) (N 1508 1996 1729 (N 1508 1729 1621 (L24 1508 1621 1283708711 22132910 851265 2553796 5107595 1702531 1702532 1702531 1702533 5107593 1702532 2553796 4256331 5958858 5958860 1702533 1702530 14471517 3405063 3405063 3405064 1702530 1702532 1702531) (L24 1623 1729 1381604269 1702531 2553798 2553797 7661391 3405063 5107594 5958860 7661392 2553797 851266 4256328 2553798 3405063 7661391 2553798 851265 851267 5107594 851265 5958860 4256328 9363925 2553795)) (N 1733 1996 1868 (L24 1733 1868 1475243498 1702532 1702531 2553798 3405063 7661391 2553797 2553798 2553796 2553797 3405064 3405062 4256329 14471517 5958861 851265 2553797 851266 2553797 17876580 851266 21281643 6810126 2553798) (L24 1877 1996 1597825762 2553798 851265 2553798 1702531 6810126 4256328 6810126 4256331 18727844 7661391 6810127 6810125 1702531 5958861 3405062 3405064 1702530 1702533 5107593 2553797 2553798 851265 2553798))))) (N 2009 4073 3096 (N 2009 3096 2503 (N 2009 2503 2255 (N 2009 2255 2123 (L24 2009 2123 1710192838 4256329 3405062 10215189 851266 17025315 3405062 851266 5958861 3405062 851266 6810126 4256328 5958861 851265 851265 1702532 4256328 851266 5107596 8512656 5107595 851265 1702531) (L24 2126 2255 1809790928 3405063 851265 9363923 851266 6810126 3405062 851266 5958861 14471517 851265 11917721 851265 6810127 6810126 4256327 851266 5107596 1702530 5107595 8512656 7661392 2553798 851265)) (N 2260 2503 2391 (L24 2260 2391 1923860534 8512658 7661392 5107593 15322784 4256328 3405064 3405062 5107594 5107595 851265 2553798 5958859 5107595 7661391 3405063 6810127 3405062 1702531 5958860 2553798 4256329 851265 2553797) (L24 2392 2503 2036227610 5958861 4256328 2553797 4256328 16174050 5107594 3405062 851266 5107596 1702530 3405063 851265 851267 1702530 3405064 1702532 2553796 9363923 3405063 1702531 2553797 11066455 2553797))) (N 2504 3096 2823 (N 2504 2823 2702 (L24 2504 2702 2131569371 2553797 21281643 4256329 3405062 851266 20430378 851265 9363923 851266 2553797 6810127 851265 851267 10215187 7661391 22984176 5107593 1702533 3405062 32348097 851266 2553797 6810126) (L24 2706 2823 2303525047 1702531 2553797 3405063 2553798 5958859 1702532 851266 10215188 6810127 8512656 1702533 3405062 3405063 5107594 2553797 11066455 2553797 4256328 3405063 851266 10215189 4256328 2553797)) (N 2827 3096 2953 (L24 2827 2953 2406528199 851266 5958861 851265 3405063 851265 9363924 851265 5958861 8512656 2553797 2553799 4256327 4256329 2553797 2553798 5107594 4256328 7661394 5107592 7661392 17876580 3405063 851265) (L24 2959 3096 2518895276 4256327 10215190 851265 11066454 8512658 3405063 9363922 9363924 851265 9363923 5107594 9363923 1702531 11066457 851265 4256327 851266 5958861 3405063 3405062 851265 851266 1702533)))) (N 3097 4073 3612 (N 3097 3612 3300 (N 3097 3300 3214 (L24 3097 3214 2636369944 2553798 4256328 6810126 5107594 851268 5107592 1702533 5107594 3405062 10215189 851266 2553797 4256329 4256328 4256328 2553798 2553797 8512657 14471517 1702532 1702531 2553797 4256329) (L24 3222 3300 2742778160 4256328 851267 3405064 1702529 3405064 851265 2553797 3405064 851265 2553797 10215190 7661391 3405062 851266 851265 851267 851265 851266 6810126 851265 5107596 1702530 2553797)) (N 3303 3612 3478 (L24 3303 3478 2811730684 9363922 17025315 3405063 851265 9363923 17876580 16174050 2553796 6810126 5958861 3405062 5107594 1702533 6810125 1702531 14471517 851268 8512655 3405063 3405063 3405064 3405062 3405063) (L24 3483 3612 2964958513 2553798 851266 3405062 3405064 4256328 10215189 10215188 5107594 1702533 3405062 7661392 851265 3405063 6810126 2553797 5107594 2553797 4256329 10215189 2553797 4256328 3405064 11066454))) (N 3614 4073 3881 (N 3614 3881 3754 (L24 3614 3754 3076474324 851265 1702531 2553798 3405063 851265 20430377 851266 5107596 851265 851265 3405063 1702532 18727845 851266 6810126 3405063 13620251 7661392 5958861 11917719 2553798 3405062 1702531) (L24 3757 3881 3198205321 2553799 1702530 5107596 3405062 5958859 6810126 3405063 5958860 851266 5958861 6810125 1702531 5958860 3405063 5107594 12768987 6810126 3405062 6810127 4256327 2553798 851265 3405064)) (N 3886 4073 3978 (L24 3886 3978 3308018600 4256328 7661393 5107594 851265 2553797 851266 5958861 851265 2553797 851266 851265 9363924 851267 5958859 851265 5958860 4256328 4256329 5107596 4256327 851266 2553797 1702531) (Ls 3984 4073 3391442642 [1702530,5107596,5107593,2553797,1702531,2553798,3405062,6810127,851265,14471517,5958861,3405062,2553798,851265,1702531,5958861,11066454]))))))),(6,10460353203,729,623,2,(N 2 4081 2003 (N 2 2003 926 (N 2 926 375 (N 2 375 193 (N 2 193 83 (L24 2 83 5107595 5107595 7661392 2553798 28091769 5107592 2553798 7661391 5107594 38306958 5107596 5107593 2553797 5107594 2553798 10215188 7661391 25537972 10215189 2553801 2553795 5107593 15322782 5107596) (L24 92 193 234949342 5107594 2553798 5107592 17876581 7661391 2553798 15322782 17876580 22984175 7661392 2553797 7661391 5107594 7661393 12768988 2553795 17876579 17876580 12768987 5107594 25537971 12768990 22984170)) (N 194 375 284 (L24 194 284 495436652 25537973 2553795 7661394 10215187 12768986 7661392 5107596 15322781 2553796 20430378 10215188 2553798 33199366 12768984 17876579 2553799 5107593 10215189 7661390 2553798 5107597 2553795 7661394) (L24 291 375 743154977 10215189 5107596 5107592 5107594 5107595 7661392 10215189 28091768 2553799 5107593 12768986 5107594 7661394 17876577 5107596 2553798 2553795 2553797 17876580 12768987 2553799 12768984 28091768))) (N 383 926 577 (N 383 577 461 (L24 383 461 978104321 7661387 10215189 7661392 35753160 2553801 5107590 2553797 12768991 5107589 30645568 10215189 5107593 7661391 2553800 5107591 2553797 25537972 5107596 2553798 2553795 2553797 2553799 5107592) (L24 464 577 1184961889 35753160 10215187 5107596 22984173 2553798 2553797 7661391 5107594 48522147 10215188 17876581 2553798 7661391 15322784 10215193 2553791 20430378 2553796 2553797 2553799 12768984 10215189 30645566)) (N 578 926 690 (L24 578 690 1476094765 30645567 20430376 10215188 5107597 5107593 20430377 2553798 10215187 30645566 28091770 10215189 20430378 10215189 5107593 7661391 10215189 7661394 17876577 5107596 5107593 2553797 7661391 12768987) (N 692 926 792 (L24 692 792 1767227642 35753160 2553797 7661392 10215188 2553798 2553799 7661390 2553799 10215186 12768987 38306957 2553799 12768984 2553797 7661392 17876579 5107594 10215192 12768984 7661391 10215189 2553798 30645567) (L24 793 926 2025161156 20430377 5107594 38306958 2553797 7661392 7661391 20430378 7661391 12768987 5107593 2553801 20430374 7661392 38306958 15322782 20430377 5107594 48522147 2553797 20430378 5107594 15322782 10215191))))) (N 928 2003 1435 (N 928 1435 1147 (N 928 1147 1044 (L24 928 1044 2369923778 7661387 17876580 7661391 2553799 22984173 2553801 10215189 17876576 2553798 7661392 20430377 15322782 22984177 15322782 10215188 2553798 10215187 5107596 5107593 20430377 28091770 35753160 5107596) (L24 1045 1147 2668718042 2553798 7661391 7661394 7661390 5107594 20430378 15322782 10215188 5107594 2553798 5107599 25537968 7661390 22984177 10215189 5107592 5107594 15322785 12768984 2553797 12768988 33199361 17876580)) (N 1149 1435 1228 (L24 1149 1228 2934312947 12768987 2553797 2553799 5107593 7661391 2553797 10215190 22984173 10215189 2553801 15322779 2553797 5107594 5107596 2553797 5107594 20430378 5107593 20430380 20430375 5107594 12768987 2553798) (N 1229 1435 1337 (L24 1229 1337 3138616721 2553801 2553795 2553798 12768983 2553798 7661392 5107593 22984176 7661394 10215185 7661392 10215189 2553797 7661391 43414552 10215189 22984175 5107594 17876579 5107596 15322782 15322783 35753160) (L24 1342 1435 3427195805 7661388 10215188 2553798 7661392 22984175 5107594 15322782 20430377 5107597 5107593 43414551 10215188 15322783 2553798 2553797 2553798 5107594 5107595 5107594 20430378 5107593 5107596 12768984)))) (N 1438 2003 1672 (N 1438 1672 1561 (L24 1438 1561 3672360332 12768984 12768986 40860757 30645564 15322782 15322785 7661390 7661391 20430379 28091769 5107592 2553798 7661392 5107593 2553798 2553797 7661391 35753161 2553797 2553799 12768984 25537971 10215189) (L24 1564 1672 3994138775 5107596 2553795 5107593 10215188 10215190 15322782 17876580 20430380 7661389 2553798 10215188 20430379 5107596 28091765 5107594 10215189 7661393 5107594 2553798 15322781 10215189 45968350 12768986)) (N 1673 2003 1779 (L24 1673 1779 4272502664 33199364 30645565 15322785 5107593 7661391 5107595 7661392 25537974 17876577 20430378 5107593 5107596 10215188 7661392 5107595 22984173 7661392 5107596 5107593 5107593 5107595 7661392 10215189) (N 1785 2003 1903 (L24 1785 1903 4558527947 20430377 10215189 2553798 35753161 5107593 2553797 25537972 7661394 2553795 15322782 20430378 2553797 20430382 25537968 25537973 5107594 5107593 15322782 2553797 12768994 33199355 2553798 2553799) (L24 1905 2003 4864983607 7661392 7661391 28091769 5107596 5107593 2553797 2553799 5107593 17876579 2553799 22984173 7661394 7661391 5107593 17876580 5107595 7661391 53629741 15322782 12768987 2553798 5107596 2553795)))))) (N 2005 4081 3086 (N 2005 3086 2587 (N 2005 2587 2238 (N 2005 2238 2132 (L24 2005 2132 5120363324 7661393 5107593 7661391 10215189 5107594 7661393 7661392 22984173 12768986 25537971 10215190 15322782 12768990 17876576 20430379 12768986 40860753 25537975 7661388 10215189 12768986 12768988 12768984) (L24 2146 2238 5480448725 5107596 5107593 10215188 10215189 2553798 5107594 25537971 20430378 10215188 7661392 5107595 25537972 7661390 20430378 5107594 7661394 5107593 10215188 2553796 5107596 17876579 15322786 5107596)) (N 2243 2587 2337 (L24 2243 2337 5728167050 2553798 33199362 12768987 2553797 2553799 5107592 7661391 10215190 17876580 7661391 10215189 10215189 7661391 2553797 5107594 2553797 30645568 7661390 2553799 15322784 10215187 28091769 5107593) (N 2341 2587 2470 (L24 2341 2470 5978439173 22984175 12768985 40860755 7661392 2553797 7661391 12768987 2553799 5107593 43414550 5107594 7661393 5107593 25537972 10215195 2553791 25537972 2553798 10215189 10215188 33199362 15322786 17876579) (L24 2472 2587 6312986603 5107593 5107596 17876579 7661391 63844930 10215189 5107593 2553798 2553797 7661392 5107595 25537972 15322782 17876580 10215189 28091768 2553799 5107593 10215188 2553798 10215189 2553799 30645563)))) (N 2596 3086 2776 (N 2596 2776 2673 (L24 2596 2673 6629657453 2553795 5107595 2553799 15322781 30645565 10215192 12768983 5107594 2553798 2553797 7661392 17876579 7661392 2553797 10215189 5107594 17876580 2553797 2553799 10215188 12768985 5107596 5107593) (L24 2674 2776 6828853630 2553799 15322781 5107594 33199365 5107593 2553797 2553799 25537971 22984175 5107594 5107593 2553801 28091766 2553801 2553792 5107595 35753160 7661392 2553797 10215189 25537972 10215189 2553798)) (N 2780 3086 2887 (L24 2780 2887 7099556131 12768985 2553797 7661391 15322783 28091769 28091769 2553797 2553798 5107594 2553798 5107596 15322781 2553798 2553799 17876577 10215188 10215190 20430377 2553798 15322783 15322782 38306958 10215189) (N 2895 3086 2985 (L24 2895 2985 7393242806 2553798 2553794 5107597 5107592 10215189 12768987 2553799 22984173 7661390 7661392 7661391 2553797 2553798 5107593 10215190 25537971 5107596 5107593 10215188 12768991 56183535 5107593 2553797) (L24 2988 3086 7630745942 7661391 2553800 7661389 17876579 17876580 2553798 7661391 10215189 33199363 5107596 5107593 5107596 2553795 10215189 2553797 7661391 2553799 15322782 17876580 10215189 43414553 5107594 10215189))))) (N 3098 4081 3634 (N 3098 3634 3333 (N 3098 3333 3205 (L24 3098 3205 7911663629 25537974 2553795 5107596 7661390 17876580 2553798 12768985 38306958 10215189 2553797 20430378 5107594 7661394 2553795 5107593 7661393 2553798 28091767 2553797 2553798 2553796 5107596 56183537) (L24 3208 3333 8192581319 10215189 33199362 15322785 5107593 20430377 7661392 22984173 2553798 10215188 20430378 7661392 7661394 2553795 25537971 2553797 7661392 7661391 20430378 28091768 25537972 25537971 5107596 5107593)) (N 3337 3634 3432 (L24 3337 3432 8522021153 15322785 2553798 5107592 2553799 10215186 30645566 12768988 5107592 5107597 5107593 7661390 2553798 5107594 38306958 2553797 7661392 7661391 2553797 10215190 22984175 15322783 12768984 12768987) (N 3435 3634 3544 (L24 3435 3544 8772293276 2553797 5107594 7661391 5107596 15322782 35753160 12768987 7661394 20430374 7661391 30645568 7661391 15322782 2553801 7661388 2553797 7661391 5107594 22984176 15322784 30645564 7661392 2553798) (L24 3548 3634 9060872357 2553795 10215189 30645566 2553798 40860760 2553795 7661388 12768986 2553799 5107593 5107596 2553794 2553799 10215188 2553798 12768988 7661388 20430377 10215190 12768986 5107594 5107599 5107590)))) (N 3637 4081 3843 (N 3637 3843 3738 (L24 3637 3738 9288160303 35753161 2553797 7661392 10215189 15322782 5107596 5107593 2553797 2553799 5107593 15322785 22984173 5107593 5107596 15322782 17876580 30645567 15322782 22984175 2553796 5107595 5107594 2553797) (L24 3743 3843 9558862805 2553801 12768980 17876581 5107596 12768984 2553797 5107594 2553797 25537972 10215189 2553797 2553799 5107593 43414551 5107596 7661394 7661388 7661391 20430378 2553797 22984174 20430380 10215187)) (N 3844 4081 3934 (L24 3844 3934 9816796318 7661391 5107594 7661393 5107594 2553798 7661391 15322784 2553795 22984174 12768987 2553798 33199361 2553798 7661391 43414552 7661391 20430378 2553797 2553798 2553799 2553795 7661394 5107593) (N 3939 4081 4044 (L24 3939 4044 10059407048 20430378 20430378 56183537 7661392 5107596 15322781 7661392 22984178 12768981 5107597 5107593 5107593 7661393 5107597 10215186 15322782 20430378 7661391 2553797 2553798 2553799 2553795 7661394) (Ls 4055 4081 10355647520 [5107596,22984173,5107595,25537972,7661390])))))))),(7,31381059609,2187,940,3,(N 1 4093 2020 (N 1 2020 970 (N 1 970 526 (N 1 526 251 (N 1 251 151 (L24 1 151 7661393 76613916 53629742 38306956 99598095 53629734 61291133 7661392 7661390 91936699 68952525 91936697 30645565 84275306 7661395 30645564 30645567 7661394 38306954 22984174 45968348 76613917 38306961 84275303) (L24 153 251 1172192903 30645564 30645570 30645563 53629744 7661388 53629742 15322783 99598089 22984175 30645565 53629740 30645566 15322786 22984173 7661390 15322783 84275310 45968348 7661392 61291131 15322782 7661391 7661391)) (N 263 526 385 (L24 263 385 2014945969 15322783 53629749 99598079 30645568 99598092 38306955 45968348 7661391 68952526 15322781 15322786 22984173 38306961 145566434 7661392 15322782 22984179 15322779 76613916 15322782 22984176 15322781 45968349) (L24 396 526 3033911042 61291130 38306956 99598095 30645561 22984173 30645566 15322786 22984173 99598089 91936701 45968346 15322785 38306961 91936695 22984172 45968349 38306958 22984174 68952525 15322784 38306956 7661394 30645567))) (N 533 970 747 (N 533 747 629 (L24 533 629 4083521674 30645567 15322783 91936701 53629740 7661390 30645565 22984175 30645565 68952525 15322782 15322785 76613913 22984176 7661391 30645567 30645563 30645567 7661392 7661391 38306961 76613913 15322782 7661390) (L24 633 747 4849660826 15322782 15322782 91936700 7661392 7661391 153227835 22984169 7661392 107259480 15322785 107259480 22984176 7661391 30645567 30645563 61291132 45968349 7661397 45968346 15322784 7661389 38306957 7661392)) (N 748 970 866 (L24 748 866 5730720850 76613914 91936698 7661394 84275307 7661394 15322776 38306960 30645564 7661392 15322782 15322788 61291131 7661394 22984169 91936698 107259481 91936698 30645567 30645567 7661390 7661391 22984180 30645561) (L24 875 970 6703717571 15322781 38306959 7661394 15322779 15322784 30645565 45968349 7661393 7661392 22984175 38306956 45968348 76613916 99598093 7661391 53629749 38306945 38306959 53629740 7661394 22984173 30645567 7661390)))) (N 976 2020 1496 (N 976 1496 1236 (N 976 1236 1099 (L24 976 1099 7477518118 45968344 91936698 7661390 15322783 45968349 7661394 45968348 7661392 22984173 84275306 53629747 22984169 91936698 22984174 84275307 38306958 53629740 7661394 15322781 22984174 76613915 38306959 38306958) (L24 1107 1236 8481160403 61291128 15322782 7661397 7661394 53629736 38306956 7661394 7661388 7661393 91936696 84275310 15322781 7661395 252825918 30645563 61291132 30645566 7661392 61291134 7661390 107259480 15322786 7661391)) (N 1245 1496 1371 (L24 1245 1371 9538432426 84275310 15322780 15322785 7661391 15322784 76613913 7661391 53629741 30645567 61291130 38306962 38306955 76613915 15322783 53629740 53629740 7661394 7661390 7661392 122582265 53629740 99598095 22984167) (L24 1381 1496 10580381671 38306958 15322786 7661388 7661394 22984173 22984175 145566439 76613913 30645566 15322786 15322781 7661392 122582264 38306959 38306958 15322781 7661392 15322782 114920880 53629736 38306956 7661390 22984180))) (N 1501 2020 1757 (N 1501 1757 1634 (L24 1501 1634 11499748652 30645567 15322782 76613916 7661394 145566435 45968352 15322781 30645565 38306961 7661394 30645561 84275306 7661392 68952528 61291128 7661391 38306957 76613917 7661390 61291131 53629743 15322783 91936697) (L24 1635 1757 12526375114 53629741 30645567 99598088 91936699 22984175 76613917 7661388 15322785 15322782 7661391 68952524 15322783 45968348 7661395 38306954 22984177 15322782 7661391 99598091 15322783 84275304 68952525 22984173)) (N 1771 2020 1878 (L24 1771 1878 13568324359 22984177 53629737 7661393 7661392 22984173 38306967 22984166 15322786 22984173 15322782 22984179 91936701 7661385 15322781 30645570 22984171 145566438 7661394 22984173 130243656 22984173 30645566 38306959) (L24 1879 2020 14395754645 91936695 15322782 38306958 61291133 22984173 107259483 45968350 15322781 7661395 61291131 38306955 53629755 38306943 22984178 22984171 22984179 61291128 84275306 38306959 7661394 114920870 7661392 99598092))))) (N 2021 4093 2986 (N 2021 2986 2488 (N 2021 2488 2252 (N 2021 2252 2129 (L24 2021 2129 15483672235 53629743 38306956 15322784 114920872 15322785 38306955 91936698 7661394 22984173 7661390 7661392 76613915 61291131 7661395 7661391 53629740 7661390 15322783 7661391 68952525 22984175 7661392 76613913) (L24 2139 2252 16387716433 7661398 38306952 15322782 38306961 38306954 38306959 53629740 68952525 30645567 15322784 7661389 15322782 22984179 99598086 53629740 38306961 76613910 15322785 15322781 38306958 7661391 45968350 84275313)) (N 2253 2488 2351 (L24 2253 2351 17261115065 22984182 22984169 45968350 22984176 61291131 7661388 91936698 7661394 15322781 99598089 7661392 22984175 45968350 22984176 53629737 7661394 7661390 30645565 91936701 22984172 7661392 15322782 15322785) (L24 2353 2488 18027254215 22984176 99598090 61291134 61291128 30645567 30645567 7661391 53629740 38306961 61291130 22984173 7661392 22984173 15322785 84275307 30645567 7661390 30645565 15322782 107259483 53629740 99598091 68952532))) (N 2489 2986 2729 (N 2489 2729 2588 (L24 2489 2588 19069203460 7661392 7661391 45968349 30645567 30645567 7661391 22984173 22984182 30645560 30645570 38306952 7661398 22984169 7661392 22984173 76613919 22984173 15322782 53629739 122582266 15322781 99598090 15322791) (L24 2593 2729 19865988179 15322781 45968353 7661388 7661391 45968349 45968349 45968348 30645568 7661394 15322781 76613920 91936692 30645570 61291131 7661394 22984169 7661392 84275306 7661392 229841744 30645567 7661391 114920875)) (N 2730 2986 2851 (L24 2730 2851 20915598815 15322784 7661389 38306961 22984170 7661393 7661391 22984174 61291134 7661391 53629740 7661394 30645567 38306955 45968348 107259484 53629740 61291130 15322783 15322782 107259482 183873397 7661390 7661392) (L24 2858 2986 21896256926 53629740 7661394 7661391 15322781 114920875 45968348 7661392 15322781 53629744 15322781 99598089 68952526 61291131 15322782 53629739 99598093 15322784 45968350 61291128 30645573 38306952 15322781 38306959)))) (N 2987 4093 3460 (N 2987 3460 3226 (N 2987 3226 3118 (L24 2987 3118 22884576430 15322783 76613916 15322782 76613916 7661394 15322781 68952526 38306955 7661391 15322784 30645564 99598093 7661394 30645561 91936698 68952524 84275305 38306961 68952521 15322782 15322789 30645561 84275309) (L24 3123 3226 23926525676 15322782 30645566 76613916 7661392 7661391 15322784 76613913 22984177 15322782 91936698 45968351 76613913 15322783 38306957 15322783 15322782 30645566 15322786 53629740 7661390 76613914 15322785 22984173)) (N 3235 3460 3349 (L24 3235 3349 24784601525 15322782 22984179 84275303 7661392 22984173 38306967 38306948 22984177 15322782 114920871 7661394 38306955 7661396 68952519 45968350 22984176 22984172 15322786 22984173 130243656 53629742 45968350 7661387) (L24 3357 3460 25719291287 15322788 22984170 22984176 15322784 45968346 15322785 45968347 30645567 15322782 76613916 7661394 53629737 38306964 22984169 7661392 22984175 30645564 30645567 7661392 191534787 45968349 15322785 7661394))) (N 3464 4093 3729 (N 3464 3729 3589 (L24 3464 3589 26539060184 91936695 107259479 22984174 22984179 22984170 114920873 7661391 76613916 7661392 22984175 30645564 45968353 22984173 91936697 61291131 7661392 7661394 38306955 15322785 7661390 15322783 107259483 7661391) (L24 3605 3729 27619316381 30645567 91936698 38306957 7661391 30645568 15322781 38306959 22984173 38306967 61291125 153227828 7661392 15322782 7661396 22984171 22984179 53629736 15322783 30645567 45968348 130243660 7661388 61291130)) (N 3734 4093 3875 (L24 3734 3875 28607635889 91936695 53629742 45968350 145566437 61291131 22984174 45968352 7661390 30645571 68952519 15322781 7661395 45968346 15322785 38306955 76613915 45968350 30645567 7661394 114920868 7661394 7661391 91936697) (N 3883 4093 4002 (L24 3883 4002 29749183220 15322782 15322785 22984175 15322783 122582264 53629740 38306965 76613907 7661391 45968349 84275309 7661389 7661394 22984173 38306957 7661392 84275307 30645567 7661391 76613913 68952524 7661392 53629740) (L24 4012 4093 30737502728 7661387 15322786 61291130 30645565 61291133 53629741 22984173 22984182 7661384 53629747 15322779 22984173 30645567 15322782 22984179 15322781 38306955 38306959 15322782 22984176 15322781 7661391 22984174)))))))),(8,94143178827,6561,1257,4,(N 9 4083 1965 (N 9 1965 1013 (N 9 1013 370 (N 9 370 181 (L24 9 181 206857577 91936694 91936698 206857573 68952521 114920875 22984175 45968350 183873393 229841748 68952522 229841750 45968350 160889214 321778446 183873396 229841745 459683489 160889236 298794254 114920874 390730966 137905047 91936698) (L24 183 370 4206103942 68952523 22984173 551620197 758477754 22984170 275810097 22984176 68952525 413715141 91936695 160889222 183873397 160889220 68952528 22984169 137905047 413715141 91936699 114920876 160889217 390730975 68952519 22984176)) (N 373 1013 569 (L24 373 569 8573097098 114920873 298794274 91936695 45968346 551620190 137905047 91936705 229841739 183873396 114920876 321778444 91936710 114920856 91936701 91936695 114920873 390730966 413715141 298794270 206857572 229841742 229841748 45968348) (N 573 1013 813 (L24 573 813 13169932001 160889229 873398628 275810094 620572709 91936699 91936701 22984173 413715150 206857560 22984179 22984173 68952522 22984173 712509414 206857568 321778443 68952526 68952525 413715141 275810090 298794271 183873396 68952521) (L24 815 1013 18732102241 45968344 91936698 482667669 68952519 206857575 252825917 45968350 597588534 344762631 22984161 482667668 68952523 137905047 321778443 45968348 252825925 160889216 91936698 68952529 68952525 91936692 574604366 22984170)))) (N 1018 1965 1366 (N 1018 1366 1153 (L24 1018 1153 23397889663 22984174 45968348 114920878 252825915 321778446 45968346 137905050 183873395 68952532 252825912 91936695 137905053 22984176 68952525 229841739 206857571 252825918 68952535 229841739 91936695 22984175 45968350 183873393) (L24 1163 1366 26730594971 229841742 114920874 68952521 505651846 91936695 229841745 206857571 413715154 206857557 275810094 229841744 436699327 160889211 298794270 114920880 137905038 45968355 137905041 114920873 22984174 413715141 183873399 22984176)) (N 1369 1965 1565 (L24 1369 1565 31465334924 91936692 91936701 482667665 160889218 850414461 68952522 137905047 45968348 91936698 206857573 22984173 183873398 45968350 22984176 68952525 91936692 321778443 160889226 137905052 45968341 229841748 114920870 827430280) (N 1578 1965 1787 (L24 1578 1787 36269027396 22984173 137905047 45968351 137905045 758477760 91936710 298794258 206857571 22984170 45968353 137905043 91936699 275810093 91936699 551620197 574604361 183873393 229841748 22984169 137905047 183873397 321778443 229841745) (L24 1809 1965 41578371706 91936699 114920873 68952522 137905051 229841742 45968355 68952525 114920867 91936696 45968348 160889230 22984169 137905051 413715135 91936701 22984175 229841752 229841739 114920870 137905047 574604365 183873396 252825918))))) (N 1973 4083 2939 (N 1973 2939 2362 (N 1973 2362 2164 (L24 1973 2164 45347776327 45968353 91936695 183873399 229841742 91936698 528636024 45968340 22984175 45968350 160889223 45968348 68952523 22984173 68952522 482667675 574604355 183873399 45968346 758477763 91936695 68952521 183873397 344762622) (L24 2167 2362 49806706187 68952521 68952523 459683490 137905053 137905041 183873399 344762622 114920867 91936696 206857578 91936695 252825918 137905047 183873396 160889222 45968355 45968350 298794261 275810100 137905040 367746793 643556889 22984173)) (N 2373 2939 2564 (L24 2373 2564 54541446137 505651838 160889224 252825917 206857573 114920871 137905047 367746791 68952532 22984166 551620189 91936698 413715144 321778440 413715143 114920881 68952516 137905047 114920874 68952522 22984173 68952522 91936700 68952532) (N 2581 2939 2769 (L24 2581 2769 59322154436 45968351 45968350 206857568 298794274 91936695 22984175 45968350 114920867 413715141 367746793 91936701 91936695 206857577 137905045 22984170 183873396 229841750 45968350 459683484 114920877 206857568 781461934 91936697) (L24 2773 2939 63735115943 137905047 45968348 160889233 137905038 45968355 206857562 114920874 528636013 114920880 91936692 68952522 321778446 275810094 68952522 252825921 482667666 22984173 160889223 68952521 114920874 68952523 229841748 91936695)))) (N 2945 4083 3535 (N 2945 3535 3165 (L24 2945 3165 67688393960 22984179 91936701 252825912 183873398 45968350 505651836 91936698 22984178 459683491 137905065 436699296 183873396 160889226 91936695 252825918 183873398 45968350 275810094 505651835 160889227 137905043 160889224 643556883) (N 3171 3535 3345 (L24 3171 3345 72882817402 68952532 183873393 160889214 114920874 298794273 873398628 91936697 183873397 45968348 183873400 321778440 275810094 252825930 45968340 45968355 68952525 114920867 114920872 22984173 68952521 114920877 252825916 91936698) (L24 3354 3535 77088921338 22984175 137905051 413715141 91936695 597588536 229841746 229841745 114920874 68952522 114920876 45968350 22984169 505651842 45968346 91936699 91936698 91936701 91936694 298794274 252825915 22984179 252825917 321778453))) (N 3541 4083 3722 (L24 3541 3722 81386961974 321778443 45968348 505651839 137905048 183873399 321778443 68952521 183873397 413715144 68952521 68952523 68952521 183873400 183873393 160889229 321778440 22984173 252825924 183873392 91936696 22984176 275810097 68952525) (N 3747 4083 3957 (L24 3747 3957 86121701927 183873393 137905047 91936697 91936699 22984175 229841752 298794261 275810094 321778446 229841742 22984179 91936695 183873399 252825915 321778446 91936710 252825908 160889220 735493585 459683490 114920874 183873399 68952519) (Ls 3965 4083 91132251967 [137905054,183873393,229841742,91936701,344762628,321778434,68952521,183873397,436699319,45968350,114920867,229841746,160889229,160889220]))))))),(9,282429536481,19683,1574,0,(N 61 4091 2293 (N 61 2293 945 (N 61 945 535 (L24 61 535 4206103942 2206480756 1723813097 275810089 1585908039 2758100946 275810088 2620195902 482667666 137905065 2275433253 5378296842 1241145423 1103240372 1379050474 275810094 4137151413 689525237 551620192 1241145417 344762622 206857566 275810100 1516955526) (L24 541 945 37303315249 344762626 1241145432 482667651 1241145423 1654860567 620572731 1310097929 413715154 413715125 1103240377 965335335 2620195893 827430282 1654860564 344762622 4412961507 68952521 137905044 2206480755 551620192 344762622 3240768609 1654860558)) (N 950 2293 1397 (L24 950 1397 65504897396 3585531218 2137528237 2482290837 896382810 2827053468 1241145417 1654860564 275810096 2206480756 689525235 137905043 2620195902 1172192908 620572698 344762631 1034287842 620572716 68952525 1930670661 413715132 1379050476 2275433289 206857557) (N 1419 2293 1834 (L24 1419 1834 97843630940 137905038 1103240376 1654860567 827430288 1103240372 1379050474 1448002994 68952523 137905043 1999623190 1999623186 275810087 137905045 2758100945 1172192908 275810088 2413338320 1654860568 275810097 68952525 206857563 5516201886 1999623192) (L24 1841 2293 126941595875 620572712 4619819074 1654860567 1930670660 551620192 275810087 1585908061 482667651 3447626175 275810094 827430282 344762625 68952525 1654860558 620572731 620572692 2758100942 827430286 1379050470 344762622 1172192898 827430288 4275056451)))) (N 2301 4091 3133 (N 2301 3133 2787 (L24 2301 2787 158659756705 1379050473 620572716 551620192 1310097942 137905052 275810089 1241145423 620572725 482667651 1999623186 2413338320 551620195 413715141 689525231 1172192917 2482290837 4619819073 827430288 4481914028 1585908040 2758100945 137905045 2758100946) (L24 2801 3133 193136018489 206857578 620572698 1103240378 551620192 1654860564 137905065 3447626166 3033911028 551620190 551620186 344762628 1723813083 1241145423 275810094 2413338336 68952510 344762622 68952522 137905044 1379050472 1172192907 620572711 1241145417)) (N 3149 4091 3635 (L24 3149 3635 217131496681 896382814 758477754 1172192907 68952525 2620195884 965335334 2137528237 2964958502 413715145 4344008985 4137151419 275810087 206857567 3309721134 275810094 1241145432 1654860558 896382834 1172192877 1654860558 827430282 1103240378 413715154) (N 3700 4091 4074 (L24 3700 4074 255124337174 68952510 551620188 275810097 827430279 3171816086 1792765615 413715141 1723813097 1999623172 620572716 206857566 1792765620 275810088 137905044 551620197 1654860558 344762628 1654860558 68952525 413715141 827430278 2758100944 3654483753) (Ls 4075 4091 280981533500 [689525228,68952535,344762609])))))),(10,847288609443,59049,1891,0,(N 59 4029 1525 (L24 59 1525 12204596693 11997739095 28132629606 4137151419 1861718148 5998869558 21099472182 4964581701 1654860558 17376035942 21720044929 13032026955 14066314788 3309721134 22547475212 5585154403 1654860558 23995478202 3516578721 8894875518 19444611654 15307460217 27512056908 25443481181) (N 1553 4029 3050 (L24 1553 3050 321249807263 5792011980 29373775038 11790881559 27718914441 3930293832 21513187350 1241145432 13652599653 11790881559 4757724095 36406932435 13238884525 19444611654 5378296827 8274302826 20685757077 2482290837 9929163389 26064053914 413715132 6619442265 19858326779 9308590702) (Ls 3131 4029 647671053775 [16962320788,827430288,9101733102,7860587706,18617181339,30614920467,8481160404,620572698,12825169389,8688017970,11584023948,6619442259,13238884523,12618311827,20478899480,4137151423,2482290837])))),(11,2541865828329,177147,2208,0,(Ls 141 3573 87500752442 [109220797305,238299921405,158866614270,78192161739,438124334643,99291633921,337591555320,52128107826,224026749054,359311600202,34752071884])),(12,7625597484987,531441,2525,0,(Ls 1469 1469 2734863941888 []))]
def bS14 : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree) := [(2,387420489,9,72,1,(N 21 1002 560 (L24 21 560 7945147 7188466 9080168 6053445 6053445 16646974 3405063 16268634 1513361 4540084 27240503 6810126 2648382 1135021 9458508 19295357 1891701 1135021 9080168 3783403 28375524 11728550 4540084 6053445) (Ls 582 1002 220194067 [10593529,2270042,18917016,22322079,20052037,2270042,7188466,18538676,31780587,16646974,8323487]))),(3,1162261467,27,389,2,(N 1 1013 394 (N 1 394 154 (L24 1 154 1135021 1135021 2270042 1135021 3405063 2270042 6810126 4540084 10215188 3405064 3405062 14755273 11350209 13620252 20430377 11350210 6810126 10215188 3405063 1135021 24970461 2270042 7945147 6810126) (L24 176 394 199763690 21565398 2270042 1135021 2270042 13620252 1135021 14755272 6810126 2270042 36320671 6810126 6810125 4540084 10215189 5675105 11350209 3405063 35185651 1135020 12485231 18160335 24970461 4540084)) (N 396 1013 592 (L24 396 592 449468302 4540084 5675105 14755272 1135021 5675106 27240503 4540083 13620252 4540084 3405062 3405063 18160336 10215188 38590714 3405062 18160336 4540083 5675105 3405063 13620253 11350208 3405063 3405064) (N 608 1013 810 (L24 608 810 690092747 3405062 1135021 6810126 30645566 3405063 4540084 10215189 4540083 19295357 15890293 9080169 4540083 13620252 1135020 17025315 14755272 9080168 26105482 9080168 4540084 9080168 5675104 5675106) (L24 816 1013 926177107 1135021 3405063 18160335 2270042 7945147 17025314 6810126 6810126 27240505 5675103 3405063 18160335 2270042 6810127 11350209 4540083 3405063 3405063 27240503 1135021 9080168 19295356 17025315))))),(4,3486784401,81,706,3,(N 11 1018 516 (N 11 516 262 (N 11 262 133 (L24 11 133 37455692 6810126 30645566 6810127 6810125 61291132 17025315 3405062 6810127 3405062 47670880 6810126 10215189 6810126 3405062 6810127 27240503 47670880 3405063 20430378 20430377 30645565 34050629 6810127) (L24 134 262 456278428 6810127 6810125 20430378 20430376 10215189 17025314 13620252 3405063 23835442 27240501 10215189 10215189 85126572 17025314 3405063 10215189 20430379 44265816 10215189 6810125 3405063 6810127 57886068)) (N 268 516 408 (L24 268 408 912556856 27240504 40860756 6810123 10215189 23835440 13620253 40860753 27240504 6810126 13620251 44265817 10215189 6810126 20430378 3405062 3405063 13620253 6810125 30645565 27240503 64696195 30645566 3405064) (L24 409 516 1392670723 3405064 61291131 6810126 10215189 6810125 3405064 13620251 61291132 6810126 3405063 13620251 13620253 37455692 3405061 6810126 3405063 6810126 20430377 3405063 54481006 13620252 3405063 6810126))) (N 517 1018 744 (N 517 744 632 (L24 517 632 1760417516 10215189 6810126 6810125 13620253 30645564 13620252 20430378 3405062 3405063 64696195 6810126 34050629 37455691 6810126 23835441 3405062 10215189 51075943 6810126 13620252 10215189 3405063 10215188) (L24 651 744 2216695943 6810126 13620251 10215190 13620251 44265817 27240503 3405063 6810127 3405062 10215189 51075943 6810126 3405063 3405062 3405064 13620251 3405063 23835442 27240501 20430378 10215188 3405063 6810127)) (N 746 1018 880 (L24 746 880 2540176919 40860753 37455692 3405063 6810126 3405063 10215189 34050628 13620252 13620252 6810125 3405063 37455694 20430375 13620252 10215189 17025314 61291132 30645567 10215188 27240505 20430375 27240503 6810127) (N 881 1018 961 (L24 881 961 2999860408 10215189 3405063 40860754 3405063 6810126 6810126 10215188 3405064 3405062 3405064 3405062 10215190 13620251 3405064 27240501 17025315 3405063 10215188 34050630 23835439 10215189 20430381 3405059) (Ls 962 1018 3275670502 [3405063,3405064,3405062,3405063,6810126,27240505,10215186,13620252,3405063,6810126,10215188,17025315,20430378,30645565,6810126,3405063,20430377])))))),(5,10460353203,243,1023,4,(N 7 1021 451 (N 7 451 199 (N 7 199 107 (L24 7 107 71506321 51075946 20430375 40860755 51075943 20430378 30645566 81721510 10215189 40860753 51075944 51075943 30645566 20430379 122582265 81721508 30645565 20430378 10215188 71506321 30645567 51075942 51075944 51075943) (L24 108 199 1103240378 10215189 10215188 102151888 51075942 40860755 10215189 20430378 51075942 81721510 71506323 51075941 71506321 10215189 10215188 71506321 10215189 30645567 30645567 30645563 30645567 71506320 10215189 51075943)) (N 201 451 267 (L24 201 267 2053252924 30645568 10215189 20430375 40860755 51075945 10215187 30645567 10215188 81721510 10215189 51075942 61291133 30645567 20430376 10215188 10215190 20430377 71506321 10215189 20430378 10215189 30645567 30645563) (N 269 451 374 (L24 269 374 2747885755 40860754 10215189 10215188 91936699 10215189 163443018 10215189 122582265 40860753 51075944 20430378 20430376 10215191 30645564 10215190 122582265 132797451 10215189 81721509 30645567 30645567 10215189 10215186) (L24 377 451 3851126131 81721510 10215189 10215188 10215190 51075942 20430378 20430378 51075942 20430381 20430374 61291132 10215189 10215188 81721510 102151890 20430374 30645567 20430376 20430377 10215190 71506320 10215189 10215189)))) (N 453 1021 748 (N 453 748 546 (L24 453 546 4627480472 10215189 20430378 112367073 30645566 20430379 51075942 10215188 40860757 61291134 61291128 20430380 10215187 10215188 20430379 61291131 122582264 30645565 20430378 20430378 91936698 40860756 10215186 71506322) (N 550 748 646 (L24 550 646 5618353772 122582265 30645567 20430375 51075944 51075943 10215189 10215189 20430378 30645567 30645564 81721509 20430381 20430374 30645567 30645565 194088588 30645563 61291132 10215189 10215188 10215189 71506321 30645567) (L24 650 748 6639872642 40860752 20430382 61291128 10215188 71506321 10215188 30645568 10215189 91936697 61291132 10215188 20430379 61291130 153227832 10215187 30645566 81721510 10215189 30645567 71506319 20430378 10215189 81721509))) (N 751 1021 858 (L24 751 858 7671606695 10215192 20430375 10215189 61291131 40860755 61291132 30645567 194088584 51075943 30645566 10215190 20430377 81721510 122582264 40860754 10215188 132797455 51075941 20430378 51075943 10215189 20430377 10215190) (N 867 1021 970 (L24 867 970 8856568583 10215189 30645564 30645570 10215185 20430378 51075943 10215189 51075944 30645565 194088585 10215188 20430378 61291132 20430378 122582264 61291131 10215190 10215188 61291132 51075945 40860753 112367075 30645568) (Ls 977 1021 9980239337 [112367075,40860760,10215183,20430378,10215189,10215188,71506321,10215189,91936697,51075943,20430378])))))),(6,31381059609,729,1340,0,(N 6 1016 489 (N 6 489 238 (N 6 238 119 (L24 6 119 183873401 91936695 245164529 61291131 245164528 214518966 122582262 214518962 306455659 153227832 61291130 91936699 30645567 153227828 61291132 306455661 122582265 91936701 91936695 61291130 183873399 429037924 91936697 30645565) (L24 122 238 3738759059 30645564 30645567 551620188 122582264 30645565 122582265 153227831 91936696 398392362 91936694 122582266 183873395 61291132 91936698 367746798 30645561 91936698 490329056 91936699 61291134 30645567 245164527 61291130)) (N 239 489 349 (L24 239 349 7324290281 306455661 122582265 183873396 183873395 490329058 61291130 91936699 91936698 91936701 61291130 30645564 490329057 30645571 30645561 122582265 122582264 30645567 398392357 61291134 61291130 91936699 91936698 122582264) (L24 350 489 10725948110 275810094 122582265 61291134 153227829 183873399 61291130 61291131 91936696 490329057 61291134 306455658 122582264 183873400 183873393 61291134 429037922 30645568 337101225 122582264 91936698 429037927 275810094 122582261))) (N 495 1016 706 (N 495 706 598 (L24 495 598 15169555183 214518964 91936697 61291132 30645567 214518962 122582263 214518963 122582265 153227829 153227832 61291130 30645565 61291133 245164528 153227832 153227829 91936698 153227829 61291133 459683494 61291128 122582265 122582264) (L24 609 706 18663149711 153227832 30645563 153227833 61291131 30645564 91936700 337101226 122582265 30645567 61291134 153227826 183873395 429037927 122582262 91936701 61291131 153227828 367746793 91936701 61291130 30645565 122582265 30645567)) (N 713 1016 809 (L24 713 809 21850288577 183873396 122582265 153227835 30645561 122582265 306455658 122582265 183873399 91936701 91936692 30645570 61291131 30645563 91936698 275810094 122582266 61291134 30645563 30645565 61291134 61291131 122582264 551620188) (N 811 1016 932 (L24 811 932 24853554047 61291134 183873395 91936698 245164528 153227832 61291134 61291128 30645573 91936692 214518962 459683490 122582266 214518962 306455659 91936698 122582264 183873397 122582262 337101228 122582265 183873396 61291131 183873398) (Ls 937 1016 28714895366 [275810097,91936701,30645561,91936698,490329056,183873396,91936699,122582265,91936697,61291131,91936699,398392358,91936699,61291140,61291125,153227828,30645570])))))),(7,94143178827,2187,1657,0,(N 3 1023 425 (N 3 425 210 (L24 3 210 275810102 1103240372 1379050474 91936695 183873399 919366979 1470987169 183873399 1562923866 735493587 1562923863 183873396 551620188 275810100 1930670654 735493585 1654860567 735493583 183873397 1011303680 551620192 91936695 183873392 1746797268) (L24 219 425 20134136881 1103240377 1838733963 275810094 827430282 643556889 91936695 735493587 1654860564 183873396 735493587 275810094 1746797261 827430286 1195177070 183873400 1011303684 1011303671 551620192 91936695 827430282 1103240378 1562923876 459683481)) (N 431 1023 630 (L24 431 630 39624716872 643556890 735493583 1011303679 551620188 275810097 643556886 183873393 1470987171 1103240376 91936710 2298417444 183873393 1838733959 551620195 1103240372 459683491 827430282 183873396 1654860564 275810096 91936696 551620197 1562923863) (N 631 1023 833 (L24 631 833 58012056488 735493583 1746797269 91936695 735493583 91936705 1746797256 919366983 459683490 2941974339 91936695 919366982 459683494 1287113774 1195177072 1654860564 367746791 643556893 91936692 735493584 735493587 183873396 183873395 551620192) (L24 834 1023 76675206203 1103240372 459683491 919366983 91936695 1562923865 1011303688 183873393 275810088 2574227547 367746792 183873398 551620186 1838733963 183873398 1287113773 275810094 2298417449 183873397 551620188 919366983 275810097 183873392 91936696))))),(8,282429536481,6561,1974,0,(N 39 959 511 (L24 39 511 10756593683 4964581701 1654860558 7722682641 827430288 8825923013 275810089 7722682641 18755086404 2758100946 5240391804 9653353281 4412961507 3309721134 5240391795 3585531218 5516201884 13790504718 1654860558 6067822083 9377543192 2206480756 6343632171 275810088) (Ls 527 959 145351919663 [7722682641,1103240372,15996985468,8274302826,8825923013,551620192,3585531231,2482290837,5240391804,2482290837,9929163389,20409946978,6067822068,2758100945,3861341320,1930670661,5792011980,7722682632,4137151419,275810087]))),(9,847288609443,19683,2291,0,(Ls 47 991 38889223307 [99291633921,72813864870,52955538089,34752071884,71159004297,105911076180,52128107826,182862092457,109220797305])),(10,2541865828329,59049,2608,0,(Ls 831 831 2062783694726 []))]
theorem v_bnd_10 : verBnd 10 12 531441 bS10 = true := by dk
theorem v_ok_10 : verA0R 10 12 4 tk4W 531441 0 4096 bS10 = true := by dk
theorem v_bnd_11 : verBnd 11 12 1594323 bS11 = true := by dk
theorem v_ok_11 : verA0R 11 12 4 tk4W 1594323 0 4096 bS11 = true := by dk
theorem v_bnd_12 : verBnd 12 12 4782969 bS12 = true := by dk
theorem v_ok_12 : verA0R 12 12 4 tk4W 4782969 0 4096 bS12 = true := by dk
theorem v_bnd_13 : verBnd 13 12 14348907 bS13 = true := by dk
theorem v_ok_13 : verA0R 13 12 4 tk4W 14348907 0 4096 bS13 = true := by dk
theorem v_bnd_14 : verBnd 14 10 43046721 bS14 = true := by dk
theorem v_ok_14 : verA0R 14 10 2 tk2W 43046721 0 1024 bS14 = true := by dk
def runHot (J NK NKm1 inv3 yl qm : ℕ) (sp : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree)) : Bool :=
  let yl_m := mod yl NK; let yn := match beq yl_m 0 with | true => 0 | false => sub NK yl_m; let yo := mod (mul yn inv3) NK; chkBkts J NK NKm1 yl qm yo (sub NK yo) sp
def runHot14G (sp : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree)) (yl qm : ℕ) : Bool :=
  match ble qm 1023 with
  | true => runHot 10 1024 1023 193 yl qm sp
  | false =>
    match runHot 10 1024 1023 193 yl 1023 sp with
    | false => false
    | true =>
      match ble (sub qm 1024) 1023 with
      | true => runHot 10 1024 1023 193 (add yl 44079842304) (sub qm 1024) sp
      | false =>
        match runHot 10 1024 1023 193 (add yl 44079842304) 1023 sp with
        | false => false
        | true => runHot 10 1024 1023 193 (add (add yl 44079842304) 44079842304) (sub (sub qm 1024) 1024) sp
def runHot14 (yl qm : ℕ) : Bool := runHot14G bS14 yl qm
def chkHot (a yl qm : ℕ) : Bool :=
  match ble a 12 with
  | true => match ble a 10 with | true => runHot 12 4096 4095 1297 yl qm bS10 | false => match ble a 11 with | true => runHot 12 4096 4095 3163 yl qm bS11 | false => runHot 12 4096 4095 3785 yl qm bS12
  | false => match ble a 13 with | true => runHot 12 4096 4095 2627 yl qm bS13 | false => runHot14 yl qm
def chkCold (p3s s0 : ℕ) : ℕ → ℕ → Bool | 0, _ => true | rem+1, z => match chkLfC 36 12 z s0 with | false => false | true => chkCold p3s s0 rem (add z p3s)
theorem chkCold_ok {n a0 yl p3s s0 : ℕ} (hn : 3650000 < n) (hs0 : 317 * a0 ≤ 3000 + s0) :
    ∀ rem base, chkCold p3s s0 rem (yl + p3s * base) = true → ∀ q, base ≤ q → q < base + rem → T^[15] n = yl + p3s * q → oddCount T n 15 = a0 → DC n
  | 0, _, _, _, h1, h2, _, _ => by om
  | rem+1, base, h, q, h1, h2, hT, ho => by
    unfold chkCold at h
    cases hc : chkLfC 36 12 (yl + p3s * base) s0 with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; rcases Nat.eq_or_lt_of_le h1 with rfl | ht
      · exact chkLfC_ok (flp := 36) hn 12 _ s0 15 (by om) (by om) (by om) hc hT (by rw [ho]; exact hs0)
      · rw [show add (yl + p3s * base) p3s = yl + p3s * (base + 1) by rw [nadd]; rg] at h; exact chkCold_ok hn hs0 rem (base + 1) h q (by om) (by om) hT ho
theorem runHot14_blk {yl q qm n : ℕ} (hn : 3650000 < n) (hqm : q ≤ qm) (hq10 : q < 1024) (hTd : T^[15] n = yl + 43046721 * q) (ho15 : oddCount T n 15 = 14) (h : runHot 10 1024 1023 193 yl qm bS14 = true) : DC n := by
  have hva : ∀ ui < 2 ^ 10, ∃ lo cnt, lo ≤ ui ∧ ui < lo + cnt ∧ verA0R 14 10 2 tk2W 43046721 lo cnt bS14 = true := fun ui hui => ⟨0, 1024, Nat.zero_le _, by om, v_ok_14⟩
  unfold runHot at h; dsimp only at h
  exact chkHotA0_ok (a0 := 14) (J := 10) (rK := 2) (W_rem := tk2W) 43046721 193 bS14 (by om) (by om) rfl tk2_ok (by decide) (by decide) v_bnd_14 hva hn hqm hq10 hTd ho15 h
theorem runHot14G_ok {sp : List (ℕ×ℕ×ℕ×ℕ×ℕ×VTree)} {yl q qm n : ℕ}
    (hblk : ∀ yl' q' qm', q' ≤ qm' → q' < 1024 → T^[15] n = yl' + 43046721 * q' → runHot 10 1024 1023 193 yl' qm' sp = true → DC n)
    (hqm : q ≤ qm) (hq3 : q < 3072) (hTd15 : T^[15] n = yl + 43046721 * q) (h : runHot14G sp yl qm = true) : DC n := by
  unfold runHot14G at h
  cases h0 : ble qm 1023 with
  | true => rw [h0] at h; have := bleT h0; exact hblk yl q qm hqm (by om) hTd15 h
  | false =>
    rw [h0] at h; have := bleF h0
    cases hr0 : runHot 10 1024 1023 193 yl 1023 sp with
    | false => rw [hr0] at h; cases h
    | true =>
      rw [hr0] at h; by_cases hq0 : q < 1024
      · exact hblk yl q 1023 (by om) hq0 hTd15 hr0
      · have hTd1 : T^[15] n = add yl 44079842304 + 43046721 * (q - 1024) := by rw [hTd15, nadd]; om
        cases h1 : ble (sub qm 1024) 1023 with
        | true =>
          rw [h1] at h; have := bleT h1; rw [nsub] at this
          exact hblk (add yl 44079842304) (q - 1024) (sub qm 1024) (Nat.sub_le_sub_right hqm 1024) (by om) hTd1 h
        | false =>
          rw [h1] at h; have := bleF h1; rw [nsub] at this
          cases hr1 : runHot 10 1024 1023 193 (add yl 44079842304) 1023 sp with
          | false => rw [hr1] at h; cases h
          | true =>
            rw [hr1] at h; by_cases hq1 : q < 2048
            · exact hblk (add yl 44079842304) (q - 1024) 1023 (by om) (by om) hTd1 hr1
            · have hTd2 : T^[15] n = add (add yl 44079842304) 44079842304 + 43046721 * (q - 2048) := by rw [hTd15, nadd, nadd]; om
              exact hblk (add (add yl 44079842304) 44079842304) (q - 2048) (sub (sub qm 1024) 1024) (by rw [nsub, nsub]; om) (by om) hTd2 h
theorem runHot14_ok {yl q qm n : ℕ} (hn : 3650000 < n) (hqm : q ≤ qm) (hq3 : q < 3072) (hTd15 : T^[15] n = yl + 43046721 * q) (ho15 : oddCount T n 15 = 14) (h : runHot14 yl qm = true) : DC n :=
  runHot14G_ok (fun _ _ _ a b c d => runHot14_blk hn a b c ho15 d) hqm hq3 hTd15 h
def chkD15One (r a y p3a p3s s0 t : ℕ) : Bool :=
  let rl := add r (sl t 15); let rm := mod rl 9
  match beq rm 2 || beq rm 4 || beq rm 5 || beq rm 8 with
  | true => true
  | false =>
    match ble rl 870000000 with
    | false => true
    | true => let yl := add y (mul p3a t); let qm := div (sub 870000000 rl) 294912; match ble a 14 with | true => chkHot a yl qm | false => chkCold p3s s0 (add qm 1) yl
def chkD15T (r a y p3a p3s s0 : ℕ) : ℕ → Bool | 0 => true | t+1 => match chkD15One r a y p3a p3s s0 t with | false => false | true => chkD15T r a y p3a p3s s0 t
theorem chkD15T_ok {r a y : ℕ} (ha10 : 10 ≤ a) (hTr : T^[15] r = y) (hor : oddCount T r 15 = a) :
    ∀ lim, chkD15T r a y (pow 3 a) (mul 9 (pow 3 a)) (sub (mul 317 a) 3000) lim = true →
    ∀ t < lim, ∀ q, let n := r + 32768 * (t + 9 * q); 3650000 < n → n ≤ 870000000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → DC n
  | 0, _, _, ht, _, _, _, _, _, _, _ => by om
  | lim+1, h, t, ht, q, hn, hn7, m2, m4, m5, m8 => by
    unfold chkD15T at h
    cases h1 : chkD15One r a y (pow 3 a) (mul 9 (pow 3 a)) (sub (mul 317 a) 3000) lim with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl; exact chkD15T_ok ha10 hTr hor lim h t hlt q hn hn7 m2 m4 m5 m8
      unfold chkD15One at h1; dsimp only at h1; set rl := r + 32768 * t
      have hrle : add r (sl t 15) = rl := by rw [nadd, nshl_eq]; dsimp [rl]; rg
      have hm9 : rl % 9 = (r + 32768 * (t + 9 * q)) % 9 := by rw [show r + 32768 * (t + 9 * q) = rl + 294912 * q by dsimp [rl]; rg, show (294912:ℕ) = 9 * 32768 by decide, mul_assoc, Nat.add_mul_mod_self_left]
      have hns : (beq (mod rl 9) 2 || beq (mod rl 9) 4 || beq (mod rl 9) 5 || beq (mod rl 9) 8) = false := by rw [nmod, hm9, beqF m2, beqF m4, beqF m5, beqF m8]; rfl
      rw [hrle, hns, bleOfLe (by om : rl ≤ 870000000)] at h1; dsimp only at h1; set qm := div (sub 870000000 rl) 294912
      have hqm : q ≤ qm := by dsimp [qm]; simp only [ndiv]; om
      have hq3072 : q < 3072 := by om
      have hp3s : mul 9 (pow 3 a) = 3 ^ (a + 2) := by rw [nmul, npow, pow_succ, pow_succ]; rg
      have hTd15 : T^[15] (r + 32768 * (t + 9 * q)) = (y + 3 ^ a * t) + 3 ^ (a + 2) * q := by obtain ⟨hTa, _⟩ := T_aff 15 r (t + 9 * q); rw [show (32768:ℕ)=2^15 by decide, hTa, hTr, hor, pow_succ, pow_succ]; rg
      have ho15 : oddCount T (r + 32768 * (t + 9 * q)) 15 = a := by obtain ⟨_, hoa⟩ := T_aff 15 r (t + 9 * q); rw [show (32768:ℕ)=2^15 by decide, hoa 15 le_rfl, hor]
      rw [show add y (mul (pow 3 a) t) = y + 3 ^ a * t by rw [nadd, nmul, npow]] at h1
      cases ha14 : ble a 14 with
      | true =>
        rw [ha14] at h1; dsimp only at h1; have hale := bleT ha14; have hc : a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 := by om
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · unfold chkHot runHot at h1; dsimp only at h1; exact chkHotA0_ok (J := 12) (rK := 4) (W_rem := tk4W) 531441 1297 bS10 (by om) (by om) rfl tk4_ok (by decide) (by decide) v_bnd_10 (fun ui hui => ⟨0, 4096, Nat.zero_le _, by om, v_ok_10⟩) hn hqm (by om) hTd15 ho15 h1
        · unfold chkHot runHot at h1; dsimp only at h1; exact chkHotA0_ok (J := 12) (rK := 4) (W_rem := tk4W) 1594323 3163 bS11 (by om) (by om) rfl tk4_ok (by decide) (by decide) v_bnd_11 (fun ui hui => ⟨0, 4096, Nat.zero_le _, by om, v_ok_11⟩) hn hqm (by om) hTd15 ho15 h1
        · unfold chkHot runHot at h1; dsimp only at h1; exact chkHotA0_ok (J := 12) (rK := 4) (W_rem := tk4W) 4782969 3785 bS12 (by om) (by om) rfl tk4_ok (by decide) (by decide) v_bnd_12 (fun ui hui => ⟨0, 4096, Nat.zero_le _, by om, v_ok_12⟩) hn hqm (by om) hTd15 ho15 h1
        · unfold chkHot runHot at h1; dsimp only at h1; exact chkHotA0_ok (J := 12) (rK := 4) (W_rem := tk4W) 14348907 2627 bS13 (by om) (by om) rfl tk4_ok (by decide) (by decide) v_bnd_13 (fun ui hui => ⟨0, 4096, Nat.zero_le _, by om, v_ok_13⟩) hn hqm (by om) hTd15 ho15 h1
        · unfold chkHot at h1; dsimp only at h1; exact runHot14_ok hn hqm hq3072 hTd15 ho15 h1
      | false => rw [ha14] at h1; dsimp only at h1; rw [show y + 3 ^ a * t = (y + 3 ^ a * t) + mul 9 (pow 3 a) * 0 by rg] at h1; exact chkCold_ok hn (by rw [nsub, nmul]; om) (add qm 1) 0 h1 q (Nat.zero_le _) (by rw [nadd]; om) (by rw [hp3s]; exact hTd15) ho15
def chkSub : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fl+1, d, r, a, y =>
    match ble (mul 317 a) (mul 200 d) with
    | true => true
    | false =>
      let s := sub (mul 317 a) (mul 200 d)
      match coalD a y s with
      | true => true
      | false =>
        match beq d 15 with
        | true => let p3a := pow 3 a; chkD15T r a y p3a (mul 9 p3a) s 9
        | false => let y1i := add y (pow 3 a); match chkSub fl (add d 1) r (stepA y a) (stepY y) with | false => false | true => chkSub fl (add d 1) (add r (sl 1 d)) (stepA y1i a) (stepY y1i)
theorem stCh0 {d r a y : ℕ} (hT : T^[d] r = y) (ho : oddCount T r d = a) : T^[d + 1] r = stepY y ∧ oddCount T r (d + 1) = stepA y a :=
  ⟨by rw [Function.iterate_succ_apply', hT, stepY_eq], by simp only [oddCount]; rw [hT, ho, stepA_eq]⟩
theorem stCh1 {d r a y : ℕ} (hT : T^[d] r = y) (ho : oddCount T r d = a) : let y1i := add y (pow 3 a); T^[d + 1] (add r (sl 1 d)) = stepY y1i ∧ oddCount T (add r (sl 1 d)) (d + 1) = stepA y1i a := by
  dsimp only; rw [show add r (sl 1 d) = r + 2 ^ d * 1 by rw [nadd, nshl_eq]; rg]; obtain ⟨hTa, hoa⟩ := T_aff d r 1; exact stCh0 (by rw [hTa, hT, ho, npow, nadd]; rg) (by rw [hoa d le_rfl, ho])
theorem chkSub_ok : ∀ fl d r a y, chkSub fl d r a y = true → 0 < d → d ≤ 15 → T^[d] r = y → oddCount T r d = a →
    ∀ q, let n := r + 2 ^ d * q; 3650000 < n → n ≤ 870000000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → DC n
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by cases h
  | fl+1, d, r, a, y, h, hd0, hd15, hTr, hor, q, hn, hn7, m2, m4, m5, m8 => by
    obtain ⟨hTa, hoa⟩ := T_aff d r q
    have hTn : T^[d] (r + 2 ^ d * q) = y + 3 ^ a * q := by rw [hTa, hTr, hor]
    have hon : oddCount T (r + 2 ^ d * q) d = a := by rw [hoa d le_rfl, hor]
    unfold chkSub at h
    cases hdr : ble (mul 317 a) (mul 200 d) with
    | true => have hl := bleT hdr; rw [nmul, nmul] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := r + 2 ^ d * q) (d := d) (by om) hd0 (by om) (by rw [hon]; exact hl); exact Or.inl ⟨j, by om, hlt⟩
    | false =>
      rw [hdr] at h; dsimp only at h; have hg := bleF hdr; rw [nmul, nmul] at hg
      cases hcb : coalD a y (sub (mul 317 a) (mul 200 d)) with
      | true => exact coalD_ok (d := d) hn (by om) (by rw [nsub, nmul, nmul]; om) (by rw [hon, nsub, nmul, nmul]; om) hcb (by rw [hon]) (by rw [hTn, Nat.add_mul_mod_self_left])
      | false =>
        rw [hcb] at h
        cases hd15b : beq d 15 with
        | true =>
          rw [hd15b] at h; dsimp only at h; have := beqT hd15b; subst this; have hqd : q = q % 9 + 9 * (q / 9) := by have := Nat.div_add_mod q 9; om
          rw [show r + 2 ^ 15 * q = r + 32768 * (q % 9 + 9 * (q / 9)) by rw [← hqd]; rfl] at hn hn7 m2 m4 m5 m8 ⊢
          exact chkD15T_ok (by om) hTr hor 9 h (q % 9) (Nat.mod_lt q (by decide)) (q / 9) hn hn7 m2 m4 m5 m8
        | false =>
          rw [hd15b] at h; dsimp only at h; have hdl : d < 15 := by have := beqNe hd15b; om
          cases hl : chkSub fl (add d 1) r (stepA y a) (stepY y) with
          | false => rw [hl] at h; cases h
          | true =>
            rw [hl] at h; rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
            · obtain ⟨hT0, ho0⟩ := stCh0 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = r + 2 ^ (d + 1) * q2 by rw [show q = 2 * q2 by om, pow_succ]; rg] at hn hn7 m2 m4 m5 m8 ⊢; exact chkSub_ok fl (d + 1) r (stepA y a) (stepY y) hl (by om) (by om) hT0 ho0 q2 hn hn7 m2 m4 m5 m8
            · obtain ⟨hT1, ho1⟩ := stCh1 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = add r (sl 1 d) + 2 ^ (d + 1) * q2 by rw [show q = 1 + 2 * q2 by om, nadd, nshl_eq, pow_succ]; rg] at hn hn7 m2 m4 m5 m8 ⊢; exact chkSub_ok fl (d + 1) _ _ _ h (by om) (by om) hT1 ho1 q2 hn hn7 m2 m4 m5 m8
def chkSm1 (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fl+1, x, p2, p3 =>
    match ble n x with
    | false => true
    | true =>
      match ble p2 p3 with
      | false => false
      | true => match beq (mod x 2) 0 with | true => chkSm1 n fl (div x 2) (mul 2 p2) p3 | false => chkSm1 n fl (div (add (mul 3 x) 1) 2) (mul 2 p2) (mul 3 p3)
theorem chkSm1_ok {n : ℕ} : ∀ fl j x p2 p3, chkSm1 n fl x p2 p3 = true → T^[j] n = x → p2 = 2 ^ j → p3 = 3 ^ oddCount T n j → ∃ j' ≤ j + fl, T^[j'] n < n ∧ ∀ i, j ≤ i → i < j' → 2 ^ i ≤ 3 ^ oddCount T n i
  | 0, _, _, _, _, h, _, _, _ => by cases h
  | fl+1, j, x, p2, p3, h, hx, hp2, hp3 => by
    unfold chkSm1 at h
    cases hlt : ble n x with
    | false => exact ⟨j, by om, by rw [hx]; exact bleF hlt, fun _ a b => by om⟩
    | true =>
      rw [hlt] at h
      cases hle : ble p2 p3 with
      | false => rw [hle] at h; cases h
      | true =>
        rw [hle] at h; have h23 : 2 ^ j ≤ 3 ^ oddCount T n j := by rw [← hp2, ← hp3]; exact bleT hle
        cases hp : beq (mod x 2) 0 with
        | true =>
          rw [hp] at h; have hm := beqT hp; rw [nmod] at hm
          obtain ⟨j', hj', hd', hal'⟩ := chkSm1_ok fl (j + 1) _ _ _ h (by rw [Function.iterate_succ_apply', hx]; unfold T; split_ifs; rfl; om) (by rw [nmul, hp2, pow_succ]; rg) (by simp only [oddCount]; rw [hx, hm, Nat.add_zero]; exact hp3)
          refine ⟨j', by om, hd', fun i a b => ?_⟩; rcases Nat.eq_or_lt_of_le a with rfl | ht; exact h23; exact hal' i (by om) b
        | false =>
          rw [hp] at h; have hm := mod2One hp
          obtain ⟨j', hj', hd', hal'⟩ := chkSm1_ok fl (j + 1) _ _ _ h (by rw [Function.iterate_succ_apply', hx]; unfold T; split_ifs; om; rfl) (by rw [nmul, hp2, pow_succ]; rg) (by simp only [oddCount]; rw [hx, hm, nmul, hp3, pow_succ]; rg)
          refine ⟨j', by om, hd', fun i a b => ?_⟩; rcases Nat.eq_or_lt_of_le a with rfl | ht; exact h23; exact hal' i (by om) b
def chkSmR : ℕ → ℕ → Bool | 0, _ => true | c+1, k => let n := add (mul 4 k) 3; match chkSm1 n 200 n 1 1 with | false => false | true => chkSmR c (add k 1)
theorem sm_ok0 : chkSmR 2500 0 = true := by dk
theorem sm_ok1 : chkSmR 2500 2500 = true := by dk
theorem sm_ok2 : chkSmR 2500 5000 = true := by dk
theorem chkSmR_sp : ∀ c b, chkSmR c b = true → ∀ k, b ≤ k → k < b + c → chkSm1 (4 * k + 3) 200 (4 * k + 3) 1 1 = true
  | 0, _, _, _, h1, h2 => by om | c+1, b, h, k, h1, h2 => by unfold chkSmR at h; dsimp only at h; cases hc : chkSm1 (add (mul 4 b) 3) 200 (add (mul 4 b) 3) 1 1 with | false => rw [hc] at h; cases h | true => rw [hc] at h; rcases Nat.eq_or_lt_of_le h1 with rfl | ht; exact hc; exact chkSmR_sp c (add b 1) h k (by rw [nadd]; om) (by rw [nadd]; om)
theorem drops_small_exact : ∀ n k : ℕ, 2 ≤ n → n ≤ 30000 → 3 ^ oddCount T n k < 2 ^ k → ∃ j, j ≤ k ∧ j ≤ 200 ∧ T^[j] n < n := by
  intro n k hn hn3 hcr; have hk1 : 1 ≤ k := by by_contra h0; have hk0 : k = 0 := (by om); subst hk0; simp [oddCount] at hcr
  rcases Nat.mod_two_eq_zero_or_one n with he | ho; exact ⟨1, hk1, by om, by change T n < n; have := tTe he; om⟩
  by_cases hm4 : n % 4 = 1
  · have hk2 : 2 ≤ k := by by_contra h1; have hk1' : k = 1 := (by om); subst hk1'; simp [oddCount, ho] at hcr
    exact ⟨2, hk2, by om, by change T (T n) < n; have h1 := tTo ho; have := tTe (by om : T n % 2 = 0); om⟩
  · set m := n / 4; have hsm : chkSm1 n 200 n 1 1 = true := by rw [show n = 4 * m + 3 by om]; by_cases h1 : m < 2500; exact chkSmR_sp 2500 0 sm_ok0 m (Nat.zero_le _) h1; by_cases h2 : m < 5000; exact chkSmR_sp 2500 2500 sm_ok1 m (by om) h2; exact chkSmR_sp 2500 5000 sm_ok2 m (by om) (by om)
    obtain ⟨j', hj', hlt', hal'⟩ := chkSm1_ok 200 0 n 1 1 hsm rfl rfl rfl; exact ⟨j', by by_contra hg; have := hal' k (Nat.zero_le _) (by om); om, by om, hlt'⟩
theorem drops_small_400 : ∀ n : ℕ, 2 ≤ n → n ≤ 30000 → ∃ j ≤ 400, T^[j] n < n := by
  intro n hn hn3; rcases Nat.mod_two_eq_zero_or_one n with he | ho; exact ⟨1, by om, by change T n < n; have := tTe he; om⟩
  by_cases hm4 : n % 4 = 1; exact ⟨2, by om, by change T (T n) < n; have h1 := tTo ho; have := tTe (by om : T n % 2 = 0); om⟩
  set m := n / 4; have hsm : chkSm1 n 200 n 1 1 = true := by rw [show n = 4 * m + 3 by om]; by_cases h1 : m < 2500; exact chkSmR_sp 2500 0 sm_ok0 m (Nat.zero_le _) h1; by_cases h2 : m < 5000; exact chkSmR_sp 2500 2500 sm_ok1 m (by om) h2; exact chkSmR_sp 2500 5000 sm_ok2 m (by om) (by om)
  obtain ⟨j', hj', hlt', _⟩ := chkSm1_ok 200 0 n 1 1 hsm rfl rfl rfl; exact ⟨j', by om, hlt'⟩
def chkBQ (p3s s0 : ℕ) : ℕ → ℕ → Bool | 0, _ => true | rem+1, z => match chkLfP 48 z s0 with | false => false | true => chkBQ p3s s0 rem (add z p3s)
theorem chkBQ_ok {n a0 yl p3s s0 : ℕ} (hn : 30000 < n) (hs0 : 317 * a0 ≤ 2400 + s0) :
    ∀ rem base, chkBQ p3s s0 rem (yl + p3s * base) = true → ∀ q, base ≤ q → q < base + rem → T^[12] n = yl + p3s * q → oddCount T n 12 = a0 → ∃ j ≤ 400, T^[j] n < n
  | 0, _, _, _, h1, h2, _, _ => by om
  | rem+1, base, h, q, h1, h2, hT, ho => by
    unfold chkBQ at h
    cases hc : chkLfP 48 (yl + p3s * base) s0 with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h; rcases Nat.eq_or_lt_of_le h1 with rfl | ht
      · exact chkLfP_ok (B := 400) hn (by om) 48 _ s0 12 (by om) (by om) hc hT (by rw [ho]; exact hs0)
      · rw [show add (yl + p3s * base) p3s = yl + p3s * (base + 1) by rw [nadd]; rg] at h; exact chkBQ_ok hn hs0 rem (base + 1) h q (by om) (by om) hT ho
def chkBTOne (r _a y p3a p3s s0 t : ℕ) : Bool := let rl := add r (sl t 12); let rm := mod rl 9; match beq rm 2 || beq rm 4 || beq rm 5 || beq rm 8 with | true => true | false => match ble rl 3650000 with | false => true | true => chkBQ p3s s0 (add (div (sub 3650000 rl) 36864) 1) (add y (mul p3a t))
def chkBT (r a y p3a p3s s0 : ℕ) : ℕ → Bool | 0 => true | t+1 => match chkBTOne r a y p3a p3s s0 t with | false => false | true => chkBT r a y p3a p3s s0 t
def chkBDfs : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fl+1, d, r, a, y =>
    match ble (mul 317 a) (mul 200 d) with
    | true => true
    | false =>
      match beq d 12 with
      | true => let p3a := pow 3 a; chkBT r a y p3a (mul 9 p3a) (sub (mul 317 a) 2400) 9
      | false => let y1i := add y (pow 3 a); match chkBDfs fl (add d 1) r (stepA y a) (stepY y) with | false => false | true => chkBDfs fl (add d 1) (add r (sl 1 d)) (stepA y1i a) (stepY y1i)
theorem chkBT_ok {r a y : ℕ} (hTr : T^[12] r = y) (hor : oddCount T r 12 = a) : ∀ lim, chkBT r a y (pow 3 a) (mul 9 (pow 3 a)) (sub (mul 317 a) 2400) lim = true →
    ∀ t < lim, ∀ q, let n := r + 4096 * (t + 9 * q); 30000 < n → n ≤ 3650000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → ∃ j ≤ 400, T^[j] n < n
  | 0, _, _, ht, _, _, _, _, _, _, _ => by om
  | lim+1, h, t, ht, q, hn, hnb, m2, m4, m5, m8 => by
    unfold chkBT at h
    cases h1 : chkBTOne r a y (pow 3 a) (mul 9 (pow 3 a)) (sub (mul 317 a) 2400) lim with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl; exact chkBT_ok hTr hor lim h t hlt q hn hnb m2 m4 m5 m8
      unfold chkBTOne at h1; dsimp only at h1; set rl := r + 4096 * t
      have hrle : add r (sl t 12) = rl := by rw [nadd, nshl_eq]; dsimp [rl]; rg
      have hm9 : rl % 9 = (r + 4096 * (t + 9 * q)) % 9 := by rw [show r + 4096 * (t + 9 * q) = rl + 36864 * q by dsimp [rl]; rg, show (36864:ℕ) = 9 * 4096 by decide, mul_assoc, Nat.add_mul_mod_self_left]
      have hns : (beq (mod rl 9) 2 || beq (mod rl 9) 4 || beq (mod rl 9) 5 || beq (mod rl 9) 8) = false := by rw [nmod, hm9, beqF m2, beqF m4, beqF m5, beqF m8]; rfl
      rw [hrle, hns, bleOfLe (by om : rl ≤ 3650000)] at h1; dsimp only at h1; set qm := div (sub 3650000 rl) 36864
      have hTd : T^[12] (r + 4096 * (t + 9 * q)) = add y (mul (pow 3 a) t) + mul 9 (pow 3 a) * q := by obtain ⟨hTa, _⟩ := T_aff 12 r (t + 9 * q); rw [show (4096:ℕ)=2^12 by decide, hTa, hTr, hor, nadd, nmul, nmul, npow]; rg
      have ho : oddCount T (r + 4096 * (t + 9 * q)) 12 = a := by obtain ⟨_, hoa⟩ := T_aff 12 r (t + 9 * q); rw [show (4096:ℕ)=2^12 by decide, hoa 12 le_rfl, hor]
      rw [show add y (mul (pow 3 a) t) = add y (mul (pow 3 a) t) + mul 9 (pow 3 a) * 0 by rg] at h1
      exact chkBQ_ok hn (by rw [nsub, nmul]; om) (add qm 1) 0 h1 q (Nat.zero_le _) (by dsimp [qm]; simp only [ndiv]; om) hTd ho
theorem chkBDfs_ok : ∀ fl d r a y, chkBDfs fl d r a y = true → 0 < d → d ≤ 12 → T^[d] r = y → oddCount T r d = a →
    ∀ q, let n := r + 2 ^ d * q; 30000 < n → n ≤ 3650000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → ∃ j ≤ 400, T^[j] n < n
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => by cases h
  | fl+1, d, r, a, y, h, hd0, hd12, hTr, hor, q, hn, hnb, m2, m4, m5, m8 => by
    obtain ⟨_, hoa⟩ := T_aff d r q; have hon : oddCount T (r + 2 ^ d * q) d = a := by rw [hoa d le_rfl, hor]
    unfold chkBDfs at h
    cases hdr : ble (mul 317 a) (mul 200 d) with
    | true => have hl := bleT hdr; rw [nmul, nmul] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := r + 2 ^ d * q) (d := d) hn hd0 (by om) (by rw [hon]; exact hl); exact ⟨j, by om, hlt⟩
    | false =>
      rw [hdr] at h
      cases hd12b : beq d 12 with
      | true =>
        rw [hd12b] at h; dsimp only at h; have := beqT hd12b; subst this; have hqd : q = q % 9 + 9 * (q / 9) := by have := Nat.div_add_mod q 9; om
        rw [show r + 2 ^ 12 * q = r + 4096 * (q % 9 + 9 * (q / 9)) by rw [← hqd]; rfl] at hn hnb m2 m4 m5 m8 ⊢; exact chkBT_ok hTr hor 9 h (q % 9) (Nat.mod_lt q (by decide)) (q / 9) hn hnb m2 m4 m5 m8
      | false =>
        rw [hd12b] at h; dsimp only at h; have hdl : d < 12 := by have := beqNe hd12b; om
        cases hl : chkBDfs fl (add d 1) r (stepA y a) (stepY y) with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h; rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
          · obtain ⟨hT0, ho0⟩ := stCh0 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = r + 2 ^ (d + 1) * q2 by rw [show q = 2 * q2 by om, pow_succ]; rg] at hn hnb m2 m4 m5 m8 ⊢; exact chkBDfs_ok fl (d + 1) r (stepA y a) (stepY y) hl (by om) (by om) hT0 ho0 q2 hn hnb m2 m4 m5 m8
          · obtain ⟨hT1, ho1⟩ := stCh1 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = add r (sl 1 d) + 2 ^ (d + 1) * q2 by rw [show q = 1 + 2 * q2 by om, nadd, nshl_eq, pow_succ]; rg] at hn hnb m2 m4 m5 m8 ⊢; exact chkBDfs_ok fl (d + 1) _ _ _ h (by om) (by om) hT1 ho1 q2 hn hnb m2 m4 m5 m8
theorem m9_2 {n J : ℕ} (hn : 5 ≤ n) (hm : n % 3 = 2) (ih : ∀ m, 2 ≤ m → m < n → ∃ j ≤ J, T^[j] m < m) : ∃ j ≤ J, T^[j] n < n := by
  set m := (2 * n - 1) / 3; have hTm : T m = n := by have := tTo (by om : m % 2 = 1); om
  obtain ⟨jm, hjm, hlt⟩ := ih m (by om) (by om); have h1 : 1 ≤ jm := by by_contra h0; have hj0 : jm = 0 := (by om); subst hj0; simp at hlt
  refine ⟨jm - 1, by om, ?_⟩; rw [show T^[jm - 1] n = T^[jm] m by rw [← hTm, ← Function.iterate_succ_apply T (jm - 1) m, show (jm - 1).succ = jm by om]]; om
theorem m9_4 {n J : ℕ} (hn : 5 ≤ n) (hm : n % 9 = 4) (ih : ∀ m, 2 ≤ m → m < n → ∃ j ≤ J, T^[j] m < m) : ∃ j ≤ J, T^[j] n < n := by
  set m := (8 * n - 5) / 9; have hT1 : T m = (12 * n - 3) / 9 := by have := tTo (by om : m % 2 = 1); om
  have hT2 : T (T m) = 2 * n := by have := tTo (by om : T m % 2 = 1); om
  have hT3 : T^[3] m = n := by change T (T (T m)) = n; rw [hT2]; have := tTe (by om : (2 * n) % 2 = 0); om
  obtain ⟨jm, hjm, hlt⟩ := ih m (by om) (by om)
  have h4 : 4 ≤ jm := by
    by_contra hg; have : jm = 0 ∨ jm = 1 ∨ jm = 2 ∨ jm = 3 := (by om)
    rcases this with rfl | rfl | rfl | rfl
    · simp at hlt
    · change T m < m at hlt; om
    · change T (T m) < m at hlt; om
    · rw [hT3] at hlt; om
  refine ⟨jm - 3, by om, ?_⟩; rw [show T^[jm - 3] n = T^[jm] m by rw [← hT3, ← Function.iterate_add_apply, show jm - 3 + 3 = jm by om]]; om
inductive Cover where | CD | CL (r a y : ℕ) | CS (l r : Cover)
open Cover
def spBCov (d r a y : ℕ) : Cover → Bool
  | CD => ble (mul 317 a) (mul 200 d)
  | CL re ae ye => beq r re && beq a ae && beq y ye
  | CS l rr => match ble d 11 with | false => false | true => let y1i := add y (pow 3 a); match spBCov (add d 1) r (stepA y a) (stepY y) l with | false => false | true => spBCov (add d 1) (add r (sl 1 d)) (stepA y1i a) (stepY y1i) rr
def BCovOk (d : ℕ) : Cover → Prop | CD => True | CL r a y => chkBDfs (13 - d) d r a y = true | CS l rr => BCovOk (d + 1) l ∧ BCovOk (d + 1) rr
theorem bcov_ok_thm : ∀ c d r a y, spBCov d r a y c = true → BCovOk d c → 0 < d → d ≤ 12 → T^[d] r = y → oddCount T r d = a →
    ∀ q, let n := r + 2 ^ d * q; 30000 < n → n ≤ 3650000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → ∃ j ≤ 400, T^[j] n < n
  | CD, d, r, a, y, h, _, hd0, hd12, _, hor, q, hn, _, _, _, _, _ => by obtain ⟨_, hoa⟩ := T_aff d r q; unfold spBCov at h; have hl := bleT h; rw [nmul, nmul] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := r + 2 ^ d * q) (d := d) hn hd0 (by om) (by rw [hoa d le_rfl, hor]; exact hl); exact ⟨j, by om, hlt⟩
  | CL re ae ye, d, r, a, y, h, hok, hd0, hd12, hTr, hor, q, hn, hnb, m2, m4, m5, m8 => by unfold spBCov at h; simp only [Bool.and_eq_true] at h; have h1 := beqT h.1.1; have h2 := beqT h.1.2; have h3 := beqT h.2; subst h1; subst h2; subst h3; exact chkBDfs_ok (13 - d) d r a y hok hd0 hd12 hTr hor q hn hnb m2 m4 m5 m8
  | CS l rr, d, r, a, y, h, ⟨hL, hR⟩, hd0, hd12, hTr, hor, q, hn, hnb, m2, m4, m5, m8 => by
    unfold spBCov at h
    cases hd11 : ble d 11 with
    | false => rw [hd11] at h; cases h
    | true =>
      rw [hd11] at h; dsimp only at h; have h11 := bleT hd11
      cases hl : spBCov (add d 1) r (stepA y a) (stepY y) l with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h; rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · obtain ⟨hT0, ho0⟩ := stCh0 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = r + 2 ^ (d + 1) * q2 by rw [show q = 2 * q2 by om, pow_succ]; rg] at hn hnb m2 m4 m5 m8 ⊢; exact bcov_ok_thm l (d + 1) r (stepA y a) (stepY y) hl hL (by om) (by om) hT0 ho0 q2 hn hnb m2 m4 m5 m8
        · obtain ⟨hT1, ho1⟩ := stCh1 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = add r (sl 1 d) + 2 ^ (d + 1) * q2 by rw [show q = 1 + 2 * q2 by om, nadd, nshl_eq, pow_succ]; rg] at hn hnb m2 m4 m5 m8 ⊢; exact bcov_ok_thm rr (d + 1) _ _ _ h hR (by om) (by om) hT1 ho1 q2 hn hnb m2 m4 m5 m8
def bCovT : Cover := (CS (CS CD (CS CD (CS (CS (CL 27 6 161) (CL 91 5 175)) (CL 59 4 76)))) (CS (CS (CS (CL 7 4 10) (CS (CL 39 5 76) (CL 103 6 593))) CD) (CS (CS (CL 15 4 20) (CS (CL 47 5 91) (CL 111 6 638))) (CS (CS (CL 31 6 182) (CL 95 5 182)) (CS (CL 63 6 364) (CS (CL 127 7 1093) (CL 255 8 6560)))))))
theorem bcov_ok : spBCov 2 3 2 8 bCovT = true := by dk
theorem bch0 : chkBDfs 6 7 27 6 161 = true := by dk
theorem bch1 : chkBDfs 6 7 91 5 175 = true := by dk
theorem bch2 : chkBDfs 7 6 59 4 76 = true := by dk
theorem bch3 : chkBDfs 7 6 7 4 10 = true := by dk
theorem bch4 : chkBDfs 6 7 39 5 76 = true := by dk
theorem bch5 : chkBDfs 6 7 103 6 593 = true := by dk
theorem bch6 : chkBDfs 7 6 15 4 20 = true := by dk
theorem bch7 : chkBDfs 6 7 47 5 91 = true := by dk
theorem bch8 : chkBDfs 6 7 111 6 638 = true := by dk
theorem bch9 : chkBDfs 6 7 31 6 182 = true := by dk
theorem bch10 : chkBDfs 6 7 95 5 182 = true := by dk
theorem bch11 : chkBDfs 6 7 63 6 364 = true := by dk
theorem bch12 : chkBDfs 5 8 127 7 1093 = true := by dk
theorem bch13 : chkBDfs 5 8 255 8 6560 = true := by dk
theorem all_bch_ok : BCovOk 2 bCovT := ⟨⟨trivial,⟨trivial,⟨⟨bch0,bch1⟩,bch2⟩⟩⟩,⟨⟨⟨bch3,⟨bch4,bch5⟩⟩,trivial⟩,⟨⟨bch6,⟨bch7,bch8⟩⟩,⟨⟨bch9,bch10⟩,⟨bch11,⟨bch12,bch13⟩⟩⟩⟩⟩⟩
theorem drops_base_400 : ∀ n : ℕ, 2 ≤ n → n ≤ 3650000 → ∃ j ≤ 400, T^[j] n < n := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn hnb; by_cases hsm : n ≤ 30000; exact drops_small_400 n hn hsm
    by_cases hm3 : n % 3 = 2; exact m9_2 (by om) hm3 (fun m a b => ih m b a (by om))
    by_cases hm9 : n % 9 = 4; exact m9_4 (by om) hm9 (fun m a b => ih m b a (by om))
    rcases Nat.mod_two_eq_zero_or_one n with he | ho; exact ⟨1, by om, by change T n < n; have := tTe he; om⟩
    by_cases hm4 : n % 4 = 1; exact ⟨2, by om, by change T (T n) < n; have h1 := tTo ho; have := tTe (by om : T n % 2 = 0); om⟩
    rw [show n = 3 + 2 ^ 2 * (n / 4) by om]; exact bcov_ok_thm bCovT 2 3 2 8 bcov_ok all_bch_ok (by om) (by om) (by decide) (by decide) (n / 4) (by om) (by om) (by om) (by om) (by om) (by om)
def spCov (d r a y : ℕ) : Cover → Bool
  | CD => match ble (mul 317 a) (mul 200 d) with | true => true | false => coalD a y (sub (mul 317 a) (mul 200 d))
  | CL re ae ye => beq r re && beq a ae && beq y ye
  | CS l rr => match ble d 14 with | false => false | true => let y1i := add y (pow 3 a); match spCov (add d 1) r (stepA y a) (stepY y) l with | false => false | true => spCov (add d 1) (add r (sl 1 d)) (stepA y1i a) (stepY y1i) rr
def CovOk (d : ℕ) : Cover → Prop | CD => True | CL r a y => chkSub (16 - d) d r a y = true | CS l rr => CovOk (d + 1) l ∧ CovOk (d + 1) rr
theorem cov_ok_thm : ∀ c d r a y, spCov d r a y c = true → CovOk d c → 0 < d → d ≤ 15 → T^[d] r = y → oddCount T r d = a →
    ∀ q, let n := r + 2 ^ d * q; 3650000 < n → n ≤ 870000000 → n % 9 ≠ 2 → n % 9 ≠ 4 → n % 9 ≠ 5 → n % 9 ≠ 8 → DC n
  | CD, d, r, a, y, h, _, hd0, hd15, hTr, hor, q, hn, _, _, _, _, _ => by
    obtain ⟨hTa, hoa⟩ := T_aff d r q
    have hTn : T^[d] (r + 2 ^ d * q) = y + 3 ^ a * q := by rw [hTa, hTr, hor]
    have hon : oddCount T (r + 2 ^ d * q) d = a := by rw [hoa d le_rfl, hor]
    unfold spCov at h; cases hdr : ble (mul 317 a) (mul 200 d) with
    | true => have hl := bleT hdr; rw [nmul, nmul] at hl; obtain ⟨j, hj, hlt⟩ := dropOfS0 (n := r + 2 ^ d * q) (d := d) (by om) hd0 (by om) (by rw [hon]; exact hl); exact Or.inl ⟨j, by om, hlt⟩
    | false => rw [hdr] at h; have hg := bleF hdr; rw [nmul, nmul] at hg; exact coalD_ok (d := d) hn (by om) (by rw [nsub, nmul, nmul]; om) (by rw [hon, nsub, nmul, nmul]; om) h (by rw [hon]) (by rw [hTn, Nat.add_mul_mod_self_left])
  | CL re ae ye, d, r, a, y, h, hok, hd0, hd15, hTr, hor, q, hn, hn7, m2, m4, m5, m8 => by unfold spCov at h; simp only [Bool.and_eq_true] at h; have h1 := beqT h.1.1; have h2 := beqT h.1.2; have h3 := beqT h.2; subst h1; subst h2; subst h3; exact chkSub_ok (16 - d) d r a y hok hd0 hd15 hTr hor q hn hn7 m2 m4 m5 m8
  | CS l rr, d, r, a, y, h, ⟨hL, hR⟩, hd0, hd15, hTr, hor, q, hn, hn7, m2, m4, m5, m8 => by
    unfold spCov at h
    cases hd14 : ble d 14 with
    | false => rw [hd14] at h; cases h
    | true =>
      rw [hd14] at h; dsimp only at h; have h14 := bleT hd14
      cases hl : spCov (add d 1) r (stepA y a) (stepY y) l with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h; rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · obtain ⟨hT0, ho0⟩ := stCh0 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = r + 2 ^ (d + 1) * q2 by rw [show q = 2 * q2 by om, pow_succ]; rg] at hn hn7 m2 m4 m5 m8 ⊢; exact cov_ok_thm l (d + 1) r (stepA y a) (stepY y) hl hL (by om) (by om) hT0 ho0 q2 hn hn7 m2 m4 m5 m8
        · obtain ⟨hT1, ho1⟩ := stCh1 hTr hor; set q2 := q / 2; rw [show r + 2 ^ d * q = add r (sl 1 d) + 2 ^ (d + 1) * q2 by rw [show q = 1 + 2 * q2 by om, nadd, nshl_eq, pow_succ]; rg] at hn hn7 m2 m4 m5 m8 ⊢; exact cov_ok_thm rr (d + 1) _ _ _ h hR (by om) (by om) hT1 ho1 q2 hn hn7 m2 m4 m5 m8
def covT : Cover := (CS (CS CD (CS CD (CS (CS (CS (CS (CL 27 7 121) (CS (CL 283 8 1822) (CS (CL 795 9 7654) (CS (CL 1819 11 78731) (CL 3867 10 55768))))) (CS (CS (CL 155 7 334) (CL 667 8 4283)) CD)) (CS (CS (CS (CL 91 8 593) (CL 603 7 1291)) (CL 347 6 496)) CD)) (CS CD (CS CD (CS (CS (CL 251 8 1619) (CL 763 7 1633)) (CL 507 6 724))))))) (CS (CS (CS (CS CD (CS (CS (CL 71 6 103) (CS (CL 327 8 2105) (CL 839 7 1795))) CD)) (CS (CS CD (CS (CS (CL 167 8 1079) (CL 679 7 1453)) (CL 423 6 604))) (CS (CS (CL 103 7 445) (CS (CL 359 8 2308) (CS (CL 871 9 8383) (CS (CL 1895 10 27337) (CL 3943 11 170585))))) (CS (CS (CL 231 7 496) (CL 743 8 4769)) CD)))) CD) (CS (CS CD (CS (CS (CS (CS (CL 47 7 103) (CL 559 8 3590)) (CL 303 6 433)) CD) (CS (CS (CS (CL 111 8 719) (CL 623 7 1333)) (CL 367 6 524)) (CS (CS (CS (CL 239 9 2308) (CS (CL 1263 11 54674) (CL 3311 10 47749))) (CL 751 8 4819)) (CS (CL 495 8 3179) (CL 1007 7 2153)))))) (CS (CS (CS (CS (CS (CL 31 8 206) (CL 543 7 1162)) (CL 287 6 410)) (CS (CS (CS (CS (CL 159 10 2308) (CL 2207 11 95498)) (CL 1183 9 11380)) (CL 671 8 4306)) (CS (CL 415 8 2666) (CL 927 7 1982)))) CD) (CS (CS CD (CS (CS (CL 191 7 410) (CL 703 8 4511)) (CS (CS (CL 447 9 4306) (CS (CL 1471 11 63665) (CL 3519 10 50746))) (CL 959 8 6151)))) (CS (CS (CS (CL 127 8 820) (CS (CL 639 9 6151) (CS (CL 1663 10 23989) (CL 3711 11 160541)))) (CS (CL 383 7 820) (CL 895 8 5741))) (CS (CS (CL 255 8 1640) (CS (CL 767 9 7381) (CS (CL 1791 10 25834) (CL 3839 11 166076)))) (CS (CS (CS (CL 511 10 7381) (CL 2559 11 110717)) (CL 1535 9 14762)) (CS (CS (CL 1023 10 14762) (CL 3071 11 132860)) (CS (CL 2047 11 88573) (CS (CL 4095 12 265720) (CL 8191 13 1594322))))))))))))
theorem cov_ok : spCov 2 3 2 8 covT = true := by dk
theorem ch0 : chkSub 7 9 27 7 121 = true := by dk
theorem ch1 : chkSub 6 10 283 8 1822 = true := by dk
theorem ch2 : chkSub 5 11 795 9 7654 = true := by dk
theorem ch3 : chkSub 4 12 1819 11 78731 = true := by dk
theorem ch4 : chkSub 4 12 3867 10 55768 = true := by dk
theorem ch5 : chkSub 6 10 155 7 334 = true := by dk
theorem ch6 : chkSub 6 10 667 8 4283 = true := by dk
theorem ch7 : chkSub 6 10 91 8 593 = true := by dk
theorem ch8 : chkSub 6 10 603 7 1291 = true := by dk
theorem ch9 : chkSub 7 9 347 6 496 = true := by dk
theorem ch10 : chkSub 6 10 251 8 1619 = true := by dk
theorem ch11 : chkSub 6 10 763 7 1633 = true := by dk
theorem ch12 : chkSub 7 9 507 6 724 = true := by dk
theorem ch13 : chkSub 7 9 71 6 103 = true := by dk
theorem ch14 : chkSub 6 10 327 8 2105 = true := by dk
theorem ch15 : chkSub 6 10 839 7 1795 = true := by dk
theorem ch16 : chkSub 6 10 167 8 1079 = true := by dk
theorem ch17 : chkSub 6 10 679 7 1453 = true := by dk
theorem ch18 : chkSub 7 9 423 6 604 = true := by dk
theorem ch19 : chkSub 7 9 103 7 445 = true := by dk
theorem ch20 : chkSub 6 10 359 8 2308 = true := by dk
theorem ch21 : chkSub 5 11 871 9 8383 = true := by dk
theorem ch22 : chkSub 4 12 1895 10 27337 = true := by dk
theorem ch23 : chkSub 4 12 3943 11 170585 = true := by dk
theorem ch24 : chkSub 6 10 231 7 496 = true := by dk
theorem ch25 : chkSub 6 10 743 8 4769 = true := by dk
theorem ch26 : chkSub 6 10 47 7 103 = true := by dk
theorem ch27 : chkSub 6 10 559 8 3590 = true := by dk
theorem ch28 : chkSub 7 9 303 6 433 = true := by dk
theorem ch29 : chkSub 6 10 111 8 719 = true := by dk
theorem ch30 : chkSub 6 10 623 7 1333 = true := by dk
theorem ch31 : chkSub 7 9 367 6 524 = true := by dk
theorem ch32 : chkSub 5 11 239 9 2308 = true := by dk
theorem ch33 : chkSub 4 12 1263 11 54674 = true := by dk
theorem ch34 : chkSub 4 12 3311 10 47749 = true := by dk
theorem ch35 : chkSub 6 10 751 8 4819 = true := by dk
theorem ch36 : chkSub 6 10 495 8 3179 = true := by dk
theorem ch37 : chkSub 6 10 1007 7 2153 = true := by dk
theorem ch38 : chkSub 6 10 31 8 206 = true := by dk
theorem ch39 : chkSub 6 10 543 7 1162 = true := by dk
theorem ch40 : chkSub 7 9 287 6 410 = true := by dk
theorem ch41 : chkSub 4 12 159 10 2308 = true := by dk
theorem ch42 : chkSub 4 12 2207 11 95498 = true := by dk
theorem ch43 : chkSub 5 11 1183 9 11380 = true := by dk
theorem ch44 : chkSub 6 10 671 8 4306 = true := by dk
theorem ch45 : chkSub 6 10 415 8 2666 = true := by dk
theorem ch46 : chkSub 6 10 927 7 1982 = true := by dk
theorem ch47 : chkSub 6 10 191 7 410 = true := by dk
theorem ch48 : chkSub 6 10 703 8 4511 = true := by dk
theorem ch49 : chkSub 5 11 447 9 4306 = true := by dk
theorem ch50 : chkSub 4 12 1471 11 63665 = true := by dk
theorem ch51 : chkSub 4 12 3519 10 50746 = true := by dk
theorem ch52 : chkSub 6 10 959 8 6151 = true := by dk
theorem ch53 : chkSub 6 10 127 8 820 = true := by dk
theorem ch54 : chkSub 5 11 639 9 6151 = true := by dk
theorem ch55 : chkSub 4 12 1663 10 23989 = true := by dk
theorem ch56 : chkSub 4 12 3711 11 160541 = true := by dk
theorem ch57 : chkSub 6 10 383 7 820 = true := by dk
theorem ch58 : chkSub 6 10 895 8 5741 = true := by dk
theorem ch59 : chkSub 6 10 255 8 1640 = true := by dk
theorem ch60 : chkSub 5 11 767 9 7381 = true := by dk
theorem ch61 : chkSub 4 12 1791 10 25834 = true := by dk
theorem ch62 : chkSub 4 12 3839 11 166076 = true := by dk
theorem ch63 : chkSub 4 12 511 10 7381 = true := by dk
theorem ch64 : chkSub 4 12 2559 11 110717 = true := by dk
theorem ch65 : chkSub 5 11 1535 9 14762 = true := by dk
theorem ch66 : chkSub 4 12 1023 10 14762 = true := by dk
theorem ch67 : chkSub 4 12 3071 11 132860 = true := by dk
theorem ch68 : chkSub 4 12 2047 11 88573 = true := by dk
theorem ch69 : chkSub 3 13 4095 12 265720 = true := by dk
theorem ch70 : chkSub 3 13 8191 13 1594322 = true := by dk
theorem all_ch_ok : CovOk 2 covT := ⟨⟨trivial,⟨trivial,⟨⟨⟨⟨ch0,⟨ch1,⟨ch2,⟨ch3,ch4⟩⟩⟩⟩,⟨⟨ch5,ch6⟩,trivial⟩⟩,⟨⟨⟨ch7,ch8⟩,ch9⟩,trivial⟩⟩,⟨trivial,⟨trivial,⟨⟨ch10,ch11⟩,ch12⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨trivial,⟨⟨ch13,⟨ch14,ch15⟩⟩,trivial⟩⟩,⟨⟨trivial,⟨⟨ch16,ch17⟩,ch18⟩⟩,⟨⟨ch19,⟨ch20,⟨ch21,⟨ch22,ch23⟩⟩⟩⟩,⟨⟨ch24,ch25⟩,trivial⟩⟩⟩⟩,trivial⟩,⟨⟨trivial,⟨⟨⟨⟨ch26,ch27⟩,ch28⟩,trivial⟩,⟨⟨⟨ch29,ch30⟩,ch31⟩,⟨⟨⟨ch32,⟨ch33,ch34⟩⟩,ch35⟩,⟨ch36,ch37⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨ch38,ch39⟩,ch40⟩,⟨⟨⟨⟨ch41,ch42⟩,ch43⟩,ch44⟩,⟨ch45,ch46⟩⟩⟩,trivial⟩,⟨⟨trivial,⟨⟨ch47,ch48⟩,⟨⟨ch49,⟨ch50,ch51⟩⟩,ch52⟩⟩⟩,⟨⟨⟨ch53,⟨ch54,⟨ch55,ch56⟩⟩⟩,⟨ch57,ch58⟩⟩,⟨⟨ch59,⟨ch60,⟨ch61,ch62⟩⟩⟩,⟨⟨⟨ch63,ch64⟩,ch65⟩,⟨⟨ch66,ch67⟩,⟨ch68,⟨ch69,ch70⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem dc_870M {n : ℕ} (hn : 3650000 < n) (hn7 : n ≤ 870000000) (m2 : n % 9 ≠ 2) (m4 : n % 9 ≠ 4) (m5 : n % 9 ≠ 5) (m8 : n % 9 ≠ 8) : DC n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho; exact Or.inl ⟨1, by om, by change T n < n; have := tTe he; om⟩
  by_cases hm4 : n % 4 = 1; exact Or.inl ⟨2, by om, by change T (T n) < n; have h1 := tTo ho; have := tTe (by om : T n % 2 = 0); om⟩
  rw [show n = 3 + 2 ^ 2 * (n / 4) by om]; exact cov_ok_thm covT 2 3 2 8 cov_ok all_ch_ok (by om) (by om) (by decide) (by decide) (n / 4) (by om) (by om) (by om) (by om) (by om) (by om)
def hopB : ℕ → ℕ | 0 => 3650000 | h+1 => (14 * hopB h) / 13
theorem hopB_74 : 870000000 ≤ hopB 74 := by dk
theorem hopB_st {h n m : ℕ} (hn : n ≤ hopB (h + 1)) (h14 : 14 * m ≤ 13 * n) : m ≤ hopB h := by
  have : 13 * hopB (h + 1) ≤ 14 * hopB h := Nat.mul_div_le (14 * hopB h) 13
  om
theorem drops_hop : ∀ h, h ≤ 74 → ∀ n, 2 ≤ n → n ≤ hopB h → n ≤ 870000000 → ∃ j ≤ 405 + 126 * h, T^[j] n < n
  | 0, _ => fun n hn hnb _ => by obtain ⟨j, hj, hl⟩ := drops_base_400 n hn hnb; exact ⟨j, by om, hl⟩
  | h+1, hh => by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn hnb hn7
      by_cases hb : n ≤ 3650000
      · obtain ⟨j, hj, hl⟩ := drops_base_400 n hn hb; exact ⟨j, by om, hl⟩
      · by_cases hm3 : n % 3 = 2
        · exact m9_2 (by om) hm3 (fun m a b => ih m b a (by om) (by om))
        · by_cases hm9 : n % 9 = 4
          · exact m9_4 (by om) hm9 (fun m a b => ih m b a (by om) (by om))
          · rcases dc_870M (by om) hn7 (by om) (by om) (by om) (by om) with ⟨j, hj, hl⟩ | ⟨d, u, m, hd, hm2, h14, hTe, hpr⟩
            · exact ⟨j, by om, hl⟩
            · obtain ⟨jm, hjm, hml⟩ := drops_hop h (by om) m hm2 (hopB_st hnb h14) (by om)
              have hu : u < jm := by by_contra hle; have := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right m (hpr jm (by om))).trans (powOcLe m jm)) (Nat.two_pow_pos jm); om
              refine ⟨d + (jm - u), by om, ?_⟩; rw [show T^[d + (jm - u)] n = T^[jm] m by rw [Nat.add_comm d _, Function.iterate_add_apply, ← hTe, ← Function.iterate_add_apply, show jm - u + u = jm by om]]; om
theorem drops_870M_10000 : ∀ n : ℕ, 2 ≤ n → n ≤ 870000000 → ∃ j ≤ 10000, T^[j] n < n := by
  intro n hn hn7; obtain ⟨j, hj, hl⟩ := drops_hop 74 le_rfl n hn (hn7.trans hopB_74) hn7; exact ⟨j, by om, hl⟩
end Collatz.S0022Direct
end
theorem Collatz.P.S0022 : Collatz.S.S0022 := by
  intro n k hn hk hc
  by_contra hno; push Not at hno
  have h870 := Collatz.S0022Cutoff.cutoff_870M n k hn hk hc hno
  by_cases h10k : k ≤ 10000
  · have h365 := Collatz.S0022Cutoff.cutoff_10000 n k hn h10k hc hno
    by_cases h400 : k ≤ 400
    · have h30k := Collatz.S0022Cutoff.cutoff_400 n k hn h400 hc hno
      obtain ⟨j, hj, _, hlt⟩ := Collatz.S0022Direct.drops_small_exact n k hn (by omega) hc
      exact (hno j hj).not_gt hlt
    · obtain ⟨j, hj, hlt⟩ := Collatz.S0022Direct.drops_base_400 n hn (by omega)
      exact (hno j (by omega)).not_gt hlt
  · obtain ⟨j, hj, hlt⟩ := Collatz.S0022Direct.drops_870M_10000 n hn h870
    exact (hno j (by omega)).not_gt hlt
