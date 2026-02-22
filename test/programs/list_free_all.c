typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_clear(Table *_Nonnull table)
{
    Entry *entry = table->head;
    while (entry != nullptr) {
        Entry *next = entry->next;
        free(entry->data);
        free(entry);
        entry = next;
    }
    table->head = nullptr;
}

void table_drain(Table *_Nonnull table)
{
    while (table->head != nullptr) {
        Entry *entry = table->head;
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

void table_kill(Table *_Nullable table)
{
    if (table == nullptr) {
        return;
    }
    Entry *entry = table->head;
    while (entry != nullptr) {
        Entry *next = entry->next;
        free(entry->data);
        free(entry);
        entry = next;
    }
    free(table);
}
