import P7FD8.Check

private theorem r_895_896 : checkRange 895 2 = true := by decide +kernel
private theorem r_897_898 : checkRange 897 2 = true := by decide +kernel
private theorem r_899_900 : checkRange 899 2 = true := by decide +kernel
private theorem r_901_902 : checkRange 901 2 = true := by decide +kernel
private theorem r_903_904 : checkRange 903 2 = true := by decide +kernel
private theorem r_905_906 : checkRange 905 2 = true := by decide +kernel
private theorem r_907_908 : checkRange 907 2 = true := by decide +kernel
private theorem r_909_910 : checkRange 909 2 = true := by decide +kernel
private theorem r_911_912 : checkRange 911 2 = true := by decide +kernel
private theorem r_913_914 : checkRange 913 2 = true := by decide +kernel
private theorem r_915_916 : checkRange 915 2 = true := by decide +kernel
private theorem r_917_918 : checkRange 917 2 = true := by decide +kernel
private theorem r_919_920 : checkRange 919 2 = true := by decide +kernel
private theorem r_921_922 : checkRange 921 2 = true := by decide +kernel
private theorem r_923_924 : checkRange 923 2 = true := by decide +kernel
private theorem r_925_926 : checkRange 925 2 = true := by decide +kernel
private theorem r_927_928 : checkRange 927 2 = true := by decide +kernel
private theorem r_929_929 : checkRange 929 1 = true := by decide +kernel

theorem slice_S09 (n : Nat) (h1 : 895 ≤ n) (h2 : n < 930) : checkRow n = true :=
  if h : n < 897 then checkRange_sound r_895_896 n (by omega) (by omega)
  else
  if h : n < 899 then checkRange_sound r_897_898 n (by omega) (by omega)
  else
  if h : n < 901 then checkRange_sound r_899_900 n (by omega) (by omega)
  else
  if h : n < 903 then checkRange_sound r_901_902 n (by omega) (by omega)
  else
  if h : n < 905 then checkRange_sound r_903_904 n (by omega) (by omega)
  else
  if h : n < 907 then checkRange_sound r_905_906 n (by omega) (by omega)
  else
  if h : n < 909 then checkRange_sound r_907_908 n (by omega) (by omega)
  else
  if h : n < 911 then checkRange_sound r_909_910 n (by omega) (by omega)
  else
  if h : n < 913 then checkRange_sound r_911_912 n (by omega) (by omega)
  else
  if h : n < 915 then checkRange_sound r_913_914 n (by omega) (by omega)
  else
  if h : n < 917 then checkRange_sound r_915_916 n (by omega) (by omega)
  else
  if h : n < 919 then checkRange_sound r_917_918 n (by omega) (by omega)
  else
  if h : n < 921 then checkRange_sound r_919_920 n (by omega) (by omega)
  else
  if h : n < 923 then checkRange_sound r_921_922 n (by omega) (by omega)
  else
  if h : n < 925 then checkRange_sound r_923_924 n (by omega) (by omega)
  else
  if h : n < 927 then checkRange_sound r_925_926 n (by omega) (by omega)
  else
  if h : n < 929 then checkRange_sound r_927_928 n (by omega) (by omega)
  else
  checkRange_sound r_929_929 n (by omega) (by omega)
