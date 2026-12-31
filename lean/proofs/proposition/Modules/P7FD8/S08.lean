import P7FD8.Check

private theorem r_855_856 : checkRange 855 2 = true := by decide +kernel
private theorem r_857_858 : checkRange 857 2 = true := by decide +kernel
private theorem r_859_860 : checkRange 859 2 = true := by decide +kernel
private theorem r_861_862 : checkRange 861 2 = true := by decide +kernel
private theorem r_863_864 : checkRange 863 2 = true := by decide +kernel
private theorem r_865_866 : checkRange 865 2 = true := by decide +kernel
private theorem r_867_868 : checkRange 867 2 = true := by decide +kernel
private theorem r_869_870 : checkRange 869 2 = true := by decide +kernel
private theorem r_871_872 : checkRange 871 2 = true := by decide +kernel
private theorem r_873_874 : checkRange 873 2 = true := by decide +kernel
private theorem r_875_876 : checkRange 875 2 = true := by decide +kernel
private theorem r_877_878 : checkRange 877 2 = true := by decide +kernel
private theorem r_879_880 : checkRange 879 2 = true := by decide +kernel
private theorem r_881_882 : checkRange 881 2 = true := by decide +kernel
private theorem r_883_884 : checkRange 883 2 = true := by decide +kernel
private theorem r_885_886 : checkRange 885 2 = true := by decide +kernel
private theorem r_887_888 : checkRange 887 2 = true := by decide +kernel
private theorem r_889_890 : checkRange 889 2 = true := by decide +kernel
private theorem r_891_892 : checkRange 891 2 = true := by decide +kernel
private theorem r_893_894 : checkRange 893 2 = true := by decide +kernel

theorem slice_S08 (n : Nat) (h1 : 855 ≤ n) (h2 : n < 895) : checkRow n = true :=
  if h : n < 857 then checkRange_sound r_855_856 n (by omega) (by omega)
  else
  if h : n < 859 then checkRange_sound r_857_858 n (by omega) (by omega)
  else
  if h : n < 861 then checkRange_sound r_859_860 n (by omega) (by omega)
  else
  if h : n < 863 then checkRange_sound r_861_862 n (by omega) (by omega)
  else
  if h : n < 865 then checkRange_sound r_863_864 n (by omega) (by omega)
  else
  if h : n < 867 then checkRange_sound r_865_866 n (by omega) (by omega)
  else
  if h : n < 869 then checkRange_sound r_867_868 n (by omega) (by omega)
  else
  if h : n < 871 then checkRange_sound r_869_870 n (by omega) (by omega)
  else
  if h : n < 873 then checkRange_sound r_871_872 n (by omega) (by omega)
  else
  if h : n < 875 then checkRange_sound r_873_874 n (by omega) (by omega)
  else
  if h : n < 877 then checkRange_sound r_875_876 n (by omega) (by omega)
  else
  if h : n < 879 then checkRange_sound r_877_878 n (by omega) (by omega)
  else
  if h : n < 881 then checkRange_sound r_879_880 n (by omega) (by omega)
  else
  if h : n < 883 then checkRange_sound r_881_882 n (by omega) (by omega)
  else
  if h : n < 885 then checkRange_sound r_883_884 n (by omega) (by omega)
  else
  if h : n < 887 then checkRange_sound r_885_886 n (by omega) (by omega)
  else
  if h : n < 889 then checkRange_sound r_887_888 n (by omega) (by omega)
  else
  if h : n < 891 then checkRange_sound r_889_890 n (by omega) (by omega)
  else
  if h : n < 893 then checkRange_sound r_891_892 n (by omega) (by omega)
  else
  checkRange_sound r_893_894 n (by omega) (by omega)
