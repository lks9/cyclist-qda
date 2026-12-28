# Mutual Recursion

Mutual recursion: the assertion about `F` needs the one about `G` at its call,
and the other way round. Both are proved with one cycle each that passes
through the other procedure (`n` decreases at every call).

```qda
program "mutual.repeat";

assert fDouble:
  (&tar == F && <0>(0 <= n)) -> exists<0> old. <#>(r == 2 * @old n);
assert gDouble by fDouble:
  (&tar == G && <0>(0 <= n)) -> exists<0> old. <#>(r == 2 * @old n);
```
