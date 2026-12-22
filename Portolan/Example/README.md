# One-message secure channel

Simple testing example.

```mermaid
flowchart TB
  subgraph Ideal[Ideal world]
    S[Sender] -->|message| F[Ideal secure-channel service]
    F -->|message, if delivered| R[Receiver]
    A[Attacker] -. sees length; -> F
  end
  subgraph Real[Real world]
    S2[Sender] -->|AEAD ciphertext| N[Attacker-controlled network]
    N -->|ciphertext, if delivered| R2[Receiver]
  end
```

The ideal service is a specification, not a trusted party in the real protocol. It hides the message contents, reveals its length to the attacker. The receiver gets the original message once.

In the real protocol, the sender and receiver start with the same secret key. The sender encrypts one message with authenticated encryption (AEAD); the receiver decrypts it, accepts one message. The attacker reads the network but does not know the key. Key establishment is outside this example.

**Proof goal:** show, assuming secure AEAD and an uncompromised shared key, that the real protocol UC-realizes the ideal service, using the UC–RC connection.
