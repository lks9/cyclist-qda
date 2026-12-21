# A Wrong Contract of PING

**Negative test:** [`pingpong.qda.md`](../pingpong.qda.md) with the contract
that `PING` does not increase `r`. It does: `PING(1, r)` adds 1.

```qda
program "../pingpong.repeat";
```

A loop whose contract is not proved is unrolled: without this limit, the
search does not end.

```qda
options --unroll 5;

assert signs: (&tar == PING -> exists<0> old. <#>(r <= @old r))
           && (&tar == PONG -> exists<0> old. <#>(s <= @old s));
```
