import DriftCost

-- Reproduced by scratch/lift1024/emit.py from exact integer records.
noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Large Large.Cert Extra

set_option maxRecDepth 23000
set_option maxHeartbeats 8000000

open Extra.Multi
def prior : Book :=
  [⟨0,44506538240⟩,
   ⟨3,651428091⟩,
   ⟨5,1327139189⟩,
   ⟨6,22843938⟩,
   ⟨7,698122247⟩,
   ⟨9,709219372⟩,
   ⟨10,725207650⟩,
   ⟨12,735501781⟩,
   ⟨13,750393289⟩,
   ⟨15,759831376⟩,
   ⟨16,773531648⟩,
   ⟨18,782065628⟩,
   ⟨20,790110824⟩,
   ⟨21,801592873⟩,
   ⟨23,808682003⟩,
   ⟨24,818777874⟩,
   ⟨26,824875843⟩,
   ⟨27,833522185⟩,
   ⟨29,838599074⟩,
   ⟨31,843149984⟩,
   ⟨32,849257155⟩,
   ⟨34,852758133⟩,
   ⟨35,857302843⟩,
   ⟨37,859737010⟩,
   ⟨38,862690886⟩,
   ⟨40,864046554⟩,
   ⟨42,864860191⟩,
   ⟨43,865131526⟩,
   ⟨44,864860191⟩,
   ⟨46,864046554⟩,
   ⟨48,862690886⟩,
   ⟨49,859737010⟩,
   ⟨51,857302843⟩,
   ⟨52,852758133⟩,
   ⟨54,849257155⟩,
   ⟨55,843149984⟩,
   ⟨57,838599074⟩,
   ⟨59,833522185⟩,
   ⟨60,824875843⟩,
   ⟨62,818777874⟩,
   ⟨63,808682003⟩,
   ⟨65,801592873⟩,
   ⟨66,790110824⟩,
   ⟨68,782065628⟩,
   ⟨70,773531648⟩,
   ⟨71,759831376⟩,
   ⟨73,750393289⟩,
   ⟨74,735501781⟩,
   ⟨76,725207650⟩,
   ⟨77,709219372⟩,
   ⟨79,698122247⟩,
   ⟨80,22843938⟩,
   ⟨81,1327139189⟩,
   ⟨83,651428091⟩,
   ⟨86,44506538240⟩]

def guess (i : ℕ) : ℕ :=
  (if i<1002 then
    0 else
    (if i<1503 then
     0 else
     (if i<1753 then
      0 else
      (if i<1878 then
       (if i<1815 then
        0 else
        (if i<1846 then
         (if i<1830 then
          0 else
          (if i<1838 then
           (if i<1834 then
            0 else
            (if i<1836 then
             0 else
             (if i<1837 then
              0 else
              3))) else
           (if i<1842 then
            (if i<1840 then
             (if i<1839 then
              5 else
              6) else
             (if i<1841 then
              7 else
              9)) else
            (if i<1844 then
             (if i<1843 then
              10 else
              12) else
             (if i<1845 then
              13 else
              15))))) else
         (if i<1862 then
          (if i<1854 then
           (if i<1850 then
            (if i<1848 then
             (if i<1847 then
              16 else
              18) else
             (if i<1849 then
              20 else
              21)) else
            (if i<1852 then
             (if i<1851 then
              23 else
              24) else
             (if i<1853 then
              26 else
              27))) else
           (if i<1858 then
            (if i<1856 then
             (if i<1855 then
              29 else
              31) else
             (if i<1857 then
              32 else
              34)) else
            (if i<1860 then
             (if i<1859 then
              35 else
              37) else
             (if i<1861 then
              38 else
              40)))) else
          (if i<1870 then
           (if i<1866 then
            (if i<1864 then
             (if i<1863 then
              42 else
              44) else
             (if i<1865 then
              46 else
              48)) else
            (if i<1868 then
             (if i<1867 then
              49 else
              51) else
             (if i<1869 then
              52 else
              54))) else
           (if i<1874 then
            (if i<1872 then
             (if i<1871 then
              55 else
              57) else
             (if i<1873 then
              59 else
              60)) else
            (if i<1876 then
             (if i<1875 then
              62 else
              63) else
             (if i<1877 then
              65 else
              66))))))) else
       (if i<1941 then
        (if i<1909 then
         (if i<1893 then
          (if i<1885 then
           (if i<1881 then
            (if i<1879 then
             68 else
             (if i<1880 then
              70 else
              71)) else
            (if i<1883 then
             (if i<1882 then
              73 else
              74) else
             (if i<1884 then
              76 else
              77))) else
           (if i<1889 then
            (if i<1887 then
             (if i<1886 then
              79 else
              80) else
             (if i<1888 then
              81 else
              83)) else
            86)) else
          86) else
         86) else
        86)))))

theorem within : ∀ b ∈ prior, b.x ≤ 2*43 ∧ 5077+b.x+3725 ≤ 10240 := by
  simp [prior]

theorem comparison : verify 10240 5077 3725 1722 282
    (cost 1868521769249163994000000000000000000 53749486613845441 2146767053684547) 74014424192224950000000000000000000 20751483960183690000000000000000000 prior guess = true := by
  decide +kernel

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.comparison
