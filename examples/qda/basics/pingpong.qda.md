# Two Loops That Call Each Other

Two loops that call each other, with different contracts: `PING` does not
decrease `r`, as `PONG` does not increase `s`, and the other way round.
Neither can be proved alone, so they are one assertion, joined by `&&`. The
variants `n` and `k` are read off the exit conditions.

```qda
program "pingpong.repeat";

assert signs: (&tar == PING -> exists<0> old. <#>(@old r <= r))
           && (&tar == PONG -> exists<0> old. <#>(s <= @old s));
```
